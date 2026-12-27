include "CliTypes.dfy"
include "StringEscaping.dfy"
include "Utf8.dfy"

// The usage diagnostics that GNU getopt_long, gnulib argmatch and coreutils print in the C locale.
// `name` is the utility name. Specifications and implementations use the same definitions.
module CliText {
  import BW = BenchWorld
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened CliTypes

  // The line that ends every usage error.
  function TryHelpText(name: string): BW.Bytes
  {
    Utf8.Encode("Try '" + name + " --help' for more information.\n")
  }

  // The one diagnostic for valid GNU input that the benchmark leaves out, such as "option '-i'",
  // "operand '+5'" or "output file 'x'".
  function NotSupportedText(name: string, feature: BW.Bytes): BW.Bytes
  {
    Utf8.Encode(name) + ": " + feature + " is not supported by this benchmark\n"
  }

  function PossibilitiesText(names: seq<string>): string
    decreases |names|
  {
    if names == [] then "" else " '--" + names[0] + "'" + PossibilitiesText(names[1..])
  }

  // The line for one command-line error.
  function OptionErrorText(name: string, error: ParseError): BW.Bytes
  {
    match error
    case UnknownShort(byte) =>
      Utf8.Encode(name) + ": invalid option -- '" + [byte] + "'\n"
    case UnknownLong(argument) =>
      Utf8.Encode(name + ": unrecognized option '" + argument + "'\n")
    case AmbiguousLong(argument, possibilities) =>
      Utf8.Encode(name + ": option '" + argument + "' is ambiguous; possibilities:" +
                  PossibilitiesText(possibilities) + "\n")
    case UnexpectedValue(option) =>
      Utf8.Encode(name + ": option '--" + option + "' doesn't allow an argument\n")
    case MissingLongValue(option) =>
      Utf8.Encode(name + ": option '--" + option + "' requires an argument\n")
    case MissingShortValue(ch) =>
      Utf8.Encode(name + ": option requires an argument -- '" + [ch] + "'\n")
  }

  // The complete diagnostic when the error ends the run.
  function ParseErrorText(name: string, error: ParseError): BW.Bytes
  {
    OptionErrorText(name, error) + TryHelpText(name)
  }

  // The diagnostic for a valid option that the benchmark leaves out. `option` is "-c" or "--full-name".
  function UnsupportedOptionText(name: string, option: string): BW.Bytes
  {
    NotSupportedText(name, "option '" + Utf8.Encode(option) + "'")
  }

  // The meaning of an option value that must be one of a few words, as in gnulib argmatch.
  datatype WordMatch<T> = WordMatched(meaning: T) | WordInvalid | WordAmbiguous

  // The meanings of the words that equal `text`, or that start with it if `abbreviated`.
  function WordMeanings<T>(text: string, words: seq<(string, T)>, abbreviated: bool): seq<T>
    decreases |words|
  {
    if words == [] then []
    else
      var word := words[0].0;
      var fits := word == text || (abbreviated && |text| <= |word| && word[..|text|] == text);
      (if fits then [words[0].1] else []) + WordMeanings(text, words[1..], abbreviated)
  }

  // An exact word wins. An abbreviation is accepted if all words that it matches have one meaning.
  function MatchWord<T(==)>(text: string, words: seq<(string, T)>): WordMatch<T>
  {
    var exact := WordMeanings(text, words, false);
    var matches := WordMeanings(text, words, true);
    if exact != [] then WordMatched(exact[0])
    else if matches == [] then WordInvalid
    else if forall meaning | meaning in matches :: meaning == matches[0] then WordMatched(matches[0])
    else WordAmbiguous
  }

  // Neighboring words with one meaning share a line.
  function WordListText<T(==)>(words: seq<(string, T)>, previous: seq<T>): BW.Bytes
    decreases |words|
  {
    if words == [] then "\n"
    else
      (if previous == [words[0].1] then ", " else "\n  - ") + Quote.SpecLocaleQuoteBytes(Utf8.Encode(words[0].0)) +
      WordListText(words[1..], [words[0].1])
  }

  // The diagnostic for a word that MatchWord does not accept. `what` is the option or value that it is for.
  function InvalidWordText<T(==)>(name: string, what: string, text: string, words: seq<(string, T)>): BW.Bytes
  {
    Utf8.Encode(name) + ": " + (if MatchWord(text, words).WordAmbiguous? then "ambiguous" else "invalid") +
    " argument " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(text)) +
    " for " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(what)) + "\n" +
    "Valid arguments are:" + WordListText(words, []) + TryHelpText(name)
  }
}

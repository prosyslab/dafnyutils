include "DdSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"

// dd from standard input to standard output: the OPERANDs, the blocks that it reads and writes and what it prints.
module DdSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened DdSchema
  import opened Emission

  const HelpText: string := "Usage: dd [OPERAND]...\n"
                            + "  or:  dd OPTION\n"
                            + "Copy a file, converting and formatting according to the operands.\n"
                            + "\n"
                            + "  bs=BYTES        read and write up to BYTES bytes at a time (default: 512);\n"
                            + "                  overrides ibs and obs\n"
                            + "  cbs=BYTES       convert BYTES bytes at a time\n"
                            + "  conv=CONVS      convert the file as per the comma separated symbol list\n"
                            + "  count=N         copy only N input blocks\n"
                            + "  ibs=BYTES       read up to BYTES bytes at a time (default: 512)\n"
                            + "  if=FILE         read from FILE instead of standard input\n"
                            + "  iflag=FLAGS     read as per the comma separated symbol list\n"
                            + "  obs=BYTES       write BYTES bytes at a time (default: 512)\n"
                            + "  of=FILE         write to FILE instead of standard output\n"
                            + "  oflag=FLAGS     write as per the comma separated symbol list\n"
                            + "  seek=N          (or oseek=N) skip N obs sized output blocks\n"
                            + "  skip=N          (or iseek=N) skip N ibs sized input blocks\n"
                            + "  status=LEVEL    The LEVEL of information to print to standard error;\n"
                            + "                  'none' suppresses everything but error messages,\n"
                            + "                  'noxfer' suppresses the final transfer statistics,\n"
                            + "                  'progress' shows periodic transfer statistics\n"
                            + "\n"
                            + "N and BYTES may be followed by the following multiplicative suffixes:\n"
                            + "c=1, w=2, b=512, kB=1000, K=1024, MB=1000*1000, M=1024*1024, xM=M,\n"
                            + "GB=1000*1000*1000, G=1024*1024*1024, and so on for T, P, E, Z, Y, R, Q.\n"
                            + "Binary prefixes can be used, too: KiB=K, MiB=M, and so on.\n"
                            + "If N ends in 'B', it counts bytes not blocks.\n"
                            + "\n"
                            + "Each CONV symbol may be:\n"
                            + "\n"
                            + "  ascii     from EBCDIC to ASCII\n"
                            + "  ebcdic    from ASCII to EBCDIC\n"
                            + "  ibm       from ASCII to alternate EBCDIC\n"
                            + "  block     pad newline-terminated records with spaces to cbs-size\n"
                            + "  unblock   replace trailing spaces in cbs-size records with newline\n"
                            + "  lcase     change upper case to lower case\n"
                            + "  ucase     change lower case to upper case\n"
                            + "  sparse    try to seek rather than write all-NUL output blocks\n"
                            + "  swab      swap every pair of input bytes\n"
                            + "  sync      pad every input block with NULs to ibs-size; when used\n"
                            + "            with block or unblock, pad with spaces rather than NULs\n"
                            + "  excl      fail if the output file already exists\n"
                            + "  nocreat   do not create the output file\n"
                            + "  notrunc   do not truncate the output file\n"
                            + "  noerror   continue after read errors\n"
                            + "  fdatasync  physically write output file data before finishing\n"
                            + "  fsync     likewise, but also write metadata\n"
                            + "\n"
                            + "Each FLAG symbol may be:\n"
                            + "\n"
                            + "  append    append mode (makes sense only for output; conv=notrunc suggested)\n"
                            + "  direct    use direct I/O for data\n"
                            + "  directory  fail unless a directory\n"
                            + "  dsync     use synchronized I/O for data\n"
                            + "  sync      likewise, but also for metadata\n"
                            + "  fullblock  accumulate full blocks of input (iflag only)\n"
                            + "  nonblock  use non-blocking I/O\n"
                            + "  noatime   do not update access time\n"
                            + "  nocache   Request to drop cache.  See also oflag=sync\n"
                            + "  noctty    do not assign controlling terminal from file\n"
                            + "  nofollow  do not follow symlinks\n"
                            + "\n"
                            + "Sending a USR1 signal to a running 'dd' process makes it\n"
                            + "print I/O statistics to standard error and then resume copying.\n"
                            + "\n"
                            + "Options are:\n"
                            + "\n"
                            + "      --help\n"
                            + "         display this help and exit\n"
                            + "      --version\n"
                            + "         output version information and exit\n"
                            + "\n"
                            + "Report bugs to: bug-coreutils@gnu.org\n"
                            + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
                            + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
                            + "Report any translation bugs to <https://translationproject.org/team/>\n"
                            + "Full documentation <https://www.gnu.org/software/coreutils/dd>\n"
                            + "or available locally via: info '(coreutils) dd invocation'\n"

  const VersionText: string := "dd (coreutils) 9.10.13-2cf49\n"
                               + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
                               + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
                               + "This is free software: you are free to change and redistribute it.\n"
                               + "There is NO WARRANTY, to the extent permitted by law.\n"
                               + "\n"
                               + "Written by Paul Rubin, David MacKenzie, and Stuart Kemp.\n"

  const OnWriteError := OutputFailure("dd: write error", 1, AtExit)

  // INTMAX_MAX.
  const Largest: nat := 9223372036854775807

  // Diagnostics

  function UsageText(line: Bytes): Bytes
  {
    "dd: " + line + "\n" + CliText.TryHelpText("dd")
  }

  // The quoting of operands and of number texts (quoteaf).
  ghost function Quoteaf(text: string): Bytes
  {
    C.QuoteafPathResult(text)
  }

  // The quoting of symbols (quote).
  ghost function Quote(text: string): Bytes
  {
    C.QuoteArgumentResult(Utf8.Encode(text))
  }

  function UnknownOperandText(quoted: Bytes): Bytes
  {
    UsageText("unrecognized operand " + quoted)
  }

  function InvalidNumberText(quoted: Bytes, tooLarge: bool): Bytes
  {
    "dd: invalid number: " + quoted + (if tooLarge then ": Value too large for defined data type" else "") + "\n"
  }

  const ZeroWarning: Bytes := "dd: warning: '0x' is a zero multiplier; use '00x' if that is intended\n"

  // The conflicts between operands.
  const TwoCharsets: Bytes := "dd: cannot combine any two of {ascii,ebcdic,ibm}\n"
  const BlockAndUnblock: Bytes := "dd: cannot combine block and unblock\n"
  const BothCases: Bytes := "dd: cannot combine lcase and ucase\n"
  const ExclAndNocreat: Bytes := "dd: cannot combine excl and nocreat\n"
  const DirectAndNocache: Bytes := "dd: cannot combine direct and nocache\n"

  ghost function ZeroWarnings(count: nat): Bytes
  {
    if count == 0 then [] else ZeroWarnings(count - 1) + ZeroWarning
  }

  // Texts with separators

  // `operand` is NAME=VALUE.
  predicate Assigns(operand: string, name: string, value: string)
  {
    operand == name + "=" + value
  }

  // The parts with `separator` between each two.
  ghost function Join(parts: seq<string>, separator: char): string
    requires parts != []
  {
    if |parts| == 1 then parts[0] else Join(parts[..|parts| - 1], separator) + [separator] + parts[|parts| - 1]
  }

  // `parts` are what stands between the separators of `text`.
  ghost predicate Parts(text: string, separator: char, parts: seq<string>)
  {
    parts != [] && (forall part | part in parts :: separator !in part) && Join(parts, separator) == text
  }

  // Numbers

  predicate Blank(ch: char)
  {
    ch == ' ' || '\t' <= ch <= '\r'
  }

  predicate Digit(ch: char)
  {
    '0' <= ch <= '9'
  }

  ghost function BlankCount(text: string): (count: nat)
    ensures count <= |text|
  {
    if text == "" || !Blank(text[0]) then 0 else 1 + BlankCount(text[1..])
  }

  ghost function DigitCount(text: string): (count: nat)
    ensures count <= |text|
  {
    if text == "" || !Digit(text[0]) then 0 else 1 + DigitCount(text[1..])
  }

  ghost function DigitsValue(digits: string): nat
  {
    if digits == "" || !Digit(digits[|digits| - 1]) then 0
    else 10 * DigitsValue(digits[..|digits| - 1]) + (digits[|digits| - 1] as int - '0' as int)
  }

  // The letters that may stand for a number on their own.
  const UnitLetters: string := "bcEGkKMPQRTwYZ"

  // The suffixes that take a second part: "B" and "D" for powers of 1000, "iB" for powers of 1024.
  const PowerLetters: string := "kKMGTPEZYRQ"

  // The length of the multiplier suffix at the start of `rest`.
  function UnitLength(rest: string): (length: nat)
    ensures length <= |rest|
  {
    if rest == "" || rest[0] !in UnitLetters + "Q" then 0
    else if rest[0] !in PowerLetters then 1
    else if 3 <= |rest| && rest[1] == 'i' && rest[2] == 'B' then 3
    else if 2 <= |rest| && (rest[1] == 'B' || rest[1] == 'D') then 2
    else 1
  }

  function Power(base: nat, exponent: nat): nat
  {
    if exponent == 0 then 1 else base * Power(base, exponent - 1)
  }

  function Exponent(letter: char): nat
  {
    match letter
    case 'k' => 1
    case 'K' => 1
    case 'M' => 2
    case 'G' => 3
    case 'T' => 4
    case 'P' => 5
    case 'E' => 6
    case 'Z' => 7
    case 'Y' => 8
    case 'R' => 9
    case _ => 10
  }

  // What a suffix of UnitLength characters multiplies by.
  function UnitValue(unit: string): nat
  {
    if unit == "" || unit == "c" then 1
    else if unit == "w" then 2
    else if unit == "b" then 512
    else Power(if |unit| == 2 then 1000 else 1024, Exponent(unit[0]))
  }

  // What is read of one factor of a number: its value, and whether nothing else follows it.
  datatype Factor = Factor(value: nat, clean: bool)

  // A factor as xstrtoumax and dd read it: blanks, "" or "+", digits, a suffix and "B". A suffix letter at the very
  // start stands for 1. One "B" may follow a number that does not end in "B".
  ghost function FactorOf(text: string): Factor
  {
    var signed := text[BlankCount(text)..];
    var unsigned := if signed != "" && signed[0] == '+' then signed[1..] else signed;
    var digits := DigitCount(unsigned);
    if digits == 0 && (text == "" || text[0] !in UnitLetters + "Q") then Factor(0, false)
    else
      var mantissa := if digits == 0 then 1 else DigitsValue(unsigned[..digits]);
      var suffixed := if digits == 0 then text else unsigned[digits..];
      var unit := UnitLength(suffixed);
      var rest := suffixed[unit..];
      var byte := rest != "" && rest[0] == 'B' && |rest| < |text| && text[|text| - |rest| - 1] != 'B';
      Factor(mantissa * UnitValue(suffixed[..unit]), rest == (if byte then "B" else ""))
  }

  // What a number text stands for. TooLarge: more than INTMAX_MAX. Broken: not a number; `n` is what GNU still
  // compares with the limits of the operand.
  datatype Reading = Fits(n: nat) | TooLarge | Broken(n: nat)

  ghost function Product(factors: seq<string>): nat
  {
    if factors == [] then 1 else Product(factors[..|factors| - 1]) * FactorOf(factors[|factors| - 1]).value
  }

  // A number is factors with "x" between them. GNU reads them up to the first one that is not clean, factor `last`, and
  // warns for each factor "0" that another one follows.
  ghost predicate NumberReadAt(text: string, reading: Reading, warnings: nat, factors: seq<string>, last: nat)
  {
    Parts(text, 'x', factors) && last < |factors| &&
    (forall j: nat {:trigger factors[j]} | j < last :: FactorOf(factors[j]).clean) &&
    (last + 1 < |factors| ==> !FactorOf(factors[last]).clean) &&
    if !FactorOf(factors[last]).clean && FactorOf(factors[last]).value <= Largest then
      reading == Broken(if last == 0 then FactorOf(factors[0]).value else 0) && warnings == 0
    else
      var product := Product(factors[..last + 1]);
      reading == (if product > Largest then TooLarge else Fits(product)) &&
      warnings == multiset(factors[..last])["0"]
  }

  ghost predicate NumberRead(text: string, reading: Reading, warnings: nat)
  {
    exists factors: seq<string>, last: nat :: NumberReadAt(text, reading, warnings, factors, last)
  }

  // Operands

  predicate TakesNumber(name: string)
  {
    name in ["ibs", "obs", "bs", "cbs", "skip", "iseek", "seek", "oseek", "count"]
  }

  function Least(name: string): nat
  {
    if name in ["ibs", "obs", "bs", "cbs"] then 1 else 0
  }

  function Most(name: string): nat
  {
    if name in ["ibs", "obs", "bs"] then Largest - 1 else Largest
  }

  function NumberFault(quoted: Bytes, name: string, reading: Reading): Bytes
  {
    var n := if reading.TooLarge? then Largest else reading.n;
    if n < Least(name) then InvalidNumberText(quoted, false)
    else if n > Most(name) || reading.TooLarge? then InvalidNumberText(quoted, true)
    else if reading.Broken? then InvalidNumberText(quoted, false)
    else []
  }

  // The symbols that GNU knows for an operand that takes a list of them; none for the other operands.
  function Symbols(name: string): seq<string>
  {
    if name == "conv" then
      ["ascii", "ebcdic", "ibm", "block", "unblock", "lcase", "ucase", "sparse", "swab", "noerror", "nocreat", "excl",
       "notrunc", "sync", "fdatasync", "fsync"]
    else if name == "iflag" || name == "oflag" then
      ["append", "direct", "directory", "dsync", "noatime", "nocache", "noctty", "nofollow", "nonblock", "sync",
       "fullblock", "count_bytes", "skip_bytes", "seek_bytes"]
    else if name == "status" then ["none", "noxfer", "progress"]
    else []
  }

  function SymbolRefusalText(name: string, quoted: Bytes): Bytes
  {
    var refusal := if name == "conv" then "invalid conversion"
                   else if name == "iflag" then "invalid input flag"
                   else if name == "oflag" then "invalid output flag"
                   else "invalid status level";
    UsageText(Utf8.Encode(refusal) + ": " + quoted)
  }

  // The first symbol of the list that GNU does not know ends the run.
  ghost predicate SymbolFault(name: string, value: string, fault: Bytes)
  {
    exists parts: seq<string> ::
      Parts(value, ',', parts) &&
      if forall part | part in parts :: part in Symbols(name) then fault == []
      else
        exists k: nat | k < |parts| ::
          parts[k] !in Symbols(name) && (forall j: nat | j < k :: parts[j] in Symbols(name)) &&
          fault == SymbolRefusalText(name, Quote(parts[k]))
  }

  // How GNU reads the operand `name`=`value`.
  ghost predicate OperandAt(operand: string, warnings: nat, fault: Bytes, name: string, value: string)
  {
    if name == "if" || name == "of" then warnings == 0 && fault == []
    else if Symbols(name) != [] then warnings == 0 && SymbolFault(name, value, fault)
    else
      exists reading: Reading ::
        NumberRead(value, reading, warnings) &&
        fault == if TakesNumber(name) then NumberFault(Quoteaf(value), name, reading)
        else UnknownOperandText(Quoteaf(operand))
  }

  // How often GNU warns while it reads one operand, and the diagnostic that ends the run at it, if any.
  ghost predicate OperandRead(operand: string, warnings: nat, fault: Bytes)
  {
    if '=' !in operand then warnings == 0 && fault == UnknownOperandText(Quoteaf(operand))
    else
      exists name: string, value: string ::
        '=' !in name && Assigns(operand, name, value) && OperandAt(operand, warnings, fault, name, value)
  }

  // `operand` is a `name` operand that lists `symbol`.
  ghost predicate Lists(operand: string, name: string, symbol: string)
  {
    exists value: string, parts: seq<string> ::
      Assigns(operand, name, value) && Parts(value, ',', parts) && symbol in parts
  }

  ghost predicate Listed(operands: seq<string>, name: string, symbol: string)
  {
    exists k: nat | k < |operands| :: Lists(operands[k], name, symbol)
  }

  ghost predicate Given(operands: seq<string>, name: string)
  {
    exists k: nat, value: string :: k < |operands| && Assigns(operands[k], name, value)
  }

  // `value` is what the last `name` operand gives.
  ghost predicate LastValue(operands: seq<string>, name: string, value: string)
  {
    exists k: nat | k < |operands| ::
      Assigns(operands[k], name, value) && forall j: nat | k < j < |operands| :: !(name + "=" <= operands[j])
  }

  // The conflicts that GNU looks for after the last operand, in its order.
  ghost function CombinationFault(operands: seq<string>): Bytes
  {
    var conv := (symbol: string) => Listed(operands, "conv", symbol);
    var uncached := (name: string) => Listed(operands, name, "direct") && Listed(operands, name, "nocache");
    if Listed(operands, "oflag", "fullblock") then SymbolRefusalText("oflag", Quote("fullblock"))
    else if (conv("ascii") && conv("ebcdic")) || (conv("ascii") && conv("ibm")) || (conv("ebcdic") && conv("ibm")) then
      TwoCharsets
    else if Given(operands, "cbs") && (conv("block") || conv("ebcdic") || conv("ibm")) &&
            (conv("unblock") || conv("ascii")) then
      BlockAndUnblock
    else if conv("lcase") && conv("ucase") then BothCases
    else if conv("excl") && conv("nocreat") then ExclAndNocreat
    else if uncached("iflag") || uncached("oflag") then DirectAndNocache
    else []
  }

  ghost function Total(counts: seq<nat>): nat
  {
    if counts == [] then 0 else Total(counts[..|counts| - 1]) + counts[|counts| - 1]
  }

  // GNU reads the operands in order, warns as it goes and ends at the first one that it refuses. After the last one
  // it checks what they give together. `counts` is how often it warned at each operand that it took.
  ghost predicate ScannedAt(operands: seq<string>, warnings: Bytes, fault: Bytes, counts: seq<nat>)
  {
    |counts| <= |operands| &&
    (forall k: nat {:trigger counts[k]} | k < |counts| :: OperandRead(operands[k], counts[k], [])) &&
    if |counts| == |operands| then warnings == ZeroWarnings(Total(counts)) && fault == CombinationFault(operands)
    else
      exists last: nat ::
        OperandRead(operands[|counts|], last, fault) && fault != [] && warnings == ZeroWarnings(Total(counts) + last)
  }

  // `fault` is empty if GNU goes on to copy.
  ghost predicate Scanned(operands: seq<string>, warnings: Bytes, fault: Bytes)
  {
    exists counts: seq<nat> :: ScannedAt(operands, warnings, fault, counts)
  }

  // Left-out operands

  // The symbols that the benchmark implements.
  function Implemented(name: string): seq<string>
  {
    if name == "conv" then ["lcase", "ucase", "swab", "sync"]
    else if name == "iflag" then ["fullblock", "count_bytes"]
    else []
  }

  // An operand that GNU takes and the benchmark leaves out.
  ghost predicate LeftOut(operand: string)
  {
    exists name: string, value: string ::
      '=' !in name && Assigns(operand, name, value) &&
      (name in ["if", "of", "skip", "iseek", "seek", "oseek"] ||
       ((name == "conv" || name == "iflag" || name == "oflag") &&
        exists parts: seq<string>, part: string :: Parts(value, ',', parts) && part in parts && part !in Implemented(name)))
  }

  // GNU prints transfer statistics unless the last status level is "none".
  ghost predicate Silent(operands: seq<string>)
  {
    exists value: string, parts: seq<string> ::
      LastValue(operands, "status", value) && Parts(value, ',', parts) && parts[|parts| - 1] == "none"
  }

  function LeftOutText(quoted: Bytes): Bytes
  {
    CliText.NotSupportedText("dd", "operand " + quoted)
  }

  const NoisyCopyText: Bytes := CliText.NotSupportedText("dd", "copying without 'status=none'")

  // The diagnostic for an accepted command line that the benchmark does not run.
  ghost predicate Refusal(operands: seq<string>, text: Bytes)
  {
    if exists k: nat | k < |operands| :: LeftOut(operands[k]) then
      exists k: nat | k < |operands| ::
        LeftOut(operands[k]) && (forall j: nat | j < k :: !LeftOut(operands[j])) &&
        text == LeftOutText(Quoteaf(operands[k]))
    else if !Silent(operands) then text == NoisyCopyText
    else text == []
  }

  // Settings of the copy

  type BlockSize = n: int | 0 < n <= 9223372036854775806 witness 512

  // `count` is -1 without a limit. `direct` says that each block read is written at once.
  datatype Config = Config(
    ibs: BlockSize, obs: BlockSize, direct: bool, fullblock: bool, lower: bool, upper: bool, swab: bool, sync: bool,
    count: int, countBytes: bool)

  // `n` is the number that the last `name` operand gives, or `otherwise` without one.
  ghost predicate Setting(operands: seq<string>, name: string, otherwise: int, n: int)
  {
    if Given(operands, name) then
      exists value: string, warnings: nat ::
        LastValue(operands, name, value) && 0 <= n && NumberRead(value, Fits(n), warnings)
    else n == otherwise
  }

  // A count that ends in "B" or iflag=count_bytes counts bytes. INTMAX_MAX sets no limit.
  ghost predicate Counted(operands: seq<string>, count: int, countBytes: bool)
  {
    var flag := Listed(operands, "iflag", "count_bytes");
    if Given(operands, "count") then
      exists value: string, warnings: nat, n: nat ::
        LastValue(operands, "count", value) && NumberRead(value, Fits(n), warnings) &&
        count == (if n == Largest then -1 else n) && countBytes == ('B' in value || flag)
    else count == -1 && countBytes == flag
  }

  // What the accepted operands ask for. bs= overrides ibs= and obs=.
  ghost predicate Configured(operands: seq<string>, config: Config)
  {
    (if Given(operands, "bs") then Setting(operands, "bs", 512, config.ibs) && config.obs == config.ibs
     else Setting(operands, "ibs", 512, config.ibs) && Setting(operands, "obs", 512, config.obs)) &&
    config.lower == Listed(operands, "conv", "lcase") && config.upper == Listed(operands, "conv", "ucase") &&
    config.swab == Listed(operands, "conv", "swab") && config.sync == Listed(operands, "conv", "sync") &&
    config.fullblock == Listed(operands, "iflag", "fullblock") &&
    config.direct == (Given(operands, "bs") && !config.lower && !config.upper && !config.swab) &&
    Counted(operands, config.count, config.countBytes)
  }

  // Input

  datatype Block = Block(data: Bytes, err: int)

  // One input block and the input that is left: one read of at most `limit` bytes, or with iflag=fullblock reads
  // until the block is full, the input ends or a read fails. A failed read loses the block.
  ghost function BlockResult(
    before: InputState, streams: TrustedStreamRequest -> TrustedStreamResult, limit: nat, fullblock: bool
  ): (Block, InputState)
    requires 0 < limit <= 9223372036854775806
    decreases limit
  {
    var read := C.ObservedReadStdinChunkResultFields(before, streams, limit);
    var after := C.ObservedReadStdinChunkRemainingFields(before, streams, limit);
    var data := C.ReadResultData(read);
    var err := C.ResultErrno(read);
    if err != 0 then (Block([], err), after)
    else if !fullblock || data == [] || limit <= |data| then (Block(data, 0), after)
    else
      var rest := BlockResult(after, streams, limit - |data|, true);
      (if rest.0.err != 0 then rest.0 else Block(data + rest.0.data, 0), rest.1)
  }

  function ReadLimit(config: Config, ordinal: nat): nat
  {
    if config.count < 0 || !config.countBytes || ordinal < config.count / config.ibs then config.ibs
    else config.count % config.ibs
  }

  predicate CountAllows(config: Config, ordinal: nat)
  {
    config.count < 0 ||
    ordinal < (if config.countBytes then config.count / config.ibs + (if config.count % config.ibs == 0 then 0 else 1)
               else config.count)
  }

  predicate Padded(config: Config, input: Bytes, output: Bytes)
  {
    if input == [] then output == []
    else (|output| == (if config.sync then config.ibs else |input|) &&
          |input| <= |output| && output[..|input|] == input &&
          forall i: nat | |input| <= i < |output| :: output[i] == '\0')
  }

  // The block after which dd reads no more. With iflag=fullblock only the end of the input leaves a block short.
  predicate Ends(config: Config, block: Block, ordinal: nat)
  {
    block.err != 0 || block.data == [] || (config.fullblock && |block.data| < ReadLimit(config, ordinal))
  }

  opaque ghost predicate InputAt(
    config: Config, streams: TrustedStreamRequest -> TrustedStreamResult, records: seq<Block>,
    states: seq<InputState>, data: Bytes, cuts: seq<nat>, i: nat)
  {
    i < |records| && |states| == |records| + 1 && |cuts| == |states| &&
    CountAllows(config, i) && cuts[i] <= cuts[i + 1] <= |data| && 0 < ReadLimit(config, i) <= 9223372036854775806 &&
    BlockResult(states[i], streams, ReadLimit(config, i), config.fullblock) == (records[i], states[i + 1]) &&
    Padded(config, records[i].data, data[cuts[i]..cuts[i + 1]]) &&
    (i + 1 < |records| ==> !Ends(config, records[i], i))
  }

  // The blocks that are read one after the other, and the data that they give: each block, padded for conv=sync.
  ghost predicate InputPartition(
    config: Config, streams: TrustedStreamRequest -> TrustedStreamResult, before: InputState, after: InputState,
    records: seq<Block>, states: seq<InputState>, data: Bytes, cuts: seq<nat>)
  {
    |states| == |records| + 1 && |cuts| == |states| &&
    states[0] == before && states[|records|] == after &&
    cuts[0] == 0 && cuts[|records|] == |data| &&
    forall i: nat | i < |records| :: InputAt(config, streams, records, states, data, cuts, i)
  }

  predicate InputEnded(config: Config, records: seq<Block>)
  {
    !CountAllows(config, |records|) || (|records| > 0 && Ends(config, records[|records| - 1], |records| - 1))
  }

  // Conversions

  function Direct(config: Config): bool
  {
    config.direct && !config.swab
  }

  // How many bytes of the data conv=swab can give out before the input ends.
  function Ready(length: nat, swab: bool): nat
  {
    if swab then length - length % 2 else length
  }

  function CaseByte(config: Config, byte: RawByte): RawByte
  {
    if config.lower && 'A' <= byte <= 'Z' then (byte as int + 32) as char
    else if config.upper && 'a' <= byte <= 'z' then (byte as int - 32) as char
    else byte
  }

  function SourceIndex(index: nat, length: nat, swab: bool): nat
    requires index < length
    ensures SourceIndex(index, length, swab) < length
  {
    if !swab then index
    else if index % 2 == 1 then index - 1
    else if index + 1 < length then index + 1
    else index
  }

  // Adjacent bytes are swapped over the whole data, then the case is changed.
  predicate Transformed(config: Config, data: Bytes, output: Bytes)
  {
    |output| == |data| &&
    forall i: nat | i < |data| :: output[i] == CaseByte(config, data[SourceIndex(i, |data|, config.swab)])
  }

  // Output

  // One write: where it ends in the output, how many blocks had been read, whether it is the one after the input
  // ended, and its result.
  datatype Write = Write(end: nat, readCount: nat, final: bool, committed: nat, err: int)

  // With bs= and no conversion each block is written when it is read. Otherwise the output goes out in blocks of obs
  // bytes, each as soon as the input holds it, and the rest after the input ended.
  predicate WriteBoundary(
    config: Config, records: seq<Block>, dataCuts: seq<nat>, length: nat, ordinal: nat, start: nat, end: nat,
    readCount: nat, final: bool)
  {
    |dataCuts| == |records| + 1 && start < end <= length && 0 < readCount <= |records| &&
    (if Direct(config) then !final && start == dataCuts[readCount - 1] && end == dataCuts[readCount]
     else if final then
       InputEnded(config, records) && readCount == |records| && end == length && end - start <= config.obs &&
       Ready(length, config.swab) < start + config.obs
     else
       start == ordinal * config.obs && end == (ordinal + 1) * config.obs &&
       Ready(dataCuts[readCount - 1], config.swab) < end <= Ready(dataCuts[readCount], config.swab))
  }

  opaque ghost predicate OutputAt(
    config: Config, streams: TrustedStreamRequest -> TrustedStreamResult, records: seq<Block>, dataCuts: seq<nat>,
    output: Bytes, writes: seq<Write>, states: seq<Bytes>, cuts: seq<nat>, j: nat)
  {
    j < |writes| && |dataCuts| == |records| + 1 && |states| == |writes| + 1 && |cuts| == |states| &&
    cuts[j] < cuts[j + 1] <= cuts[|writes|] <= |output| && cuts[j + 1] == writes[j].end &&
    WriteBoundary(config, records, dataCuts, |output|, j, cuts[j], cuts[j + 1], writes[j].readCount, writes[j].final) &&
    C.WriteStdoutSpec(states[j], streams, states[j + 1], output[cuts[j]..cuts[j + 1]], writes[j].committed,
                      writes[j].err) &&
    (j + 1 < |writes| ==> writes[j].err == 0) &&
    (writes[j].final ==> j + 1 == |writes|)
  }

  // The writes, in order, up to the first one that fails.
  ghost predicate OutputPartition(
    config: Config, streams: TrustedStreamRequest -> TrustedStreamResult, before: Bytes, after: Bytes,
    records: seq<Block>, dataCuts: seq<nat>, output: Bytes, writes: seq<Write>, states: seq<Bytes>, cuts: seq<nat>)
  {
    |dataCuts| == |records| + 1 && |output| == dataCuts[|records|] &&
    |states| == |writes| + 1 && |cuts| == |states| &&
    states[0] == before && states[|writes|] == after && cuts[0] == 0 && cuts[|writes|] <= |output| &&
    forall j: nat | j < |writes| :: OutputAt(config, streams, records, dataCuts, output, writes, states, cuts, j)
  }

  // The copy ends when the input ends or a write fails. A write that fails ends it before the next read.
  ghost predicate CopyRelation(
    config: Config, streams: TrustedStreamRequest -> TrustedStreamResult, preIn: InputState, postIn: InputState,
    preOut: Bytes, postOut: Bytes, data: Bytes, output: Bytes, records: seq<Block>, inputStates: seq<InputState>,
    dataCuts: seq<nat>, writes: seq<Write>, outputStates: seq<Bytes>, outputCuts: seq<nat>, readErr: int,
    writeErr: int)
  {
    InputPartition(config, streams, preIn, postIn, records, inputStates, data, dataCuts) &&
    OutputPartition(config, streams, preOut, postOut, records, dataCuts, output, writes, outputStates, outputCuts) &&
    readErr == (if |records| == 0 then 0 else records[|records| - 1].err) &&
    writeErr == (if |writes| == 0 then 0 else writes[|writes| - 1].err) &&
    (if writeErr == 0 then InputEnded(config, records) && outputCuts[|writes|] == |output|
     else |writes| > 0 && writes[|writes| - 1].readCount == |records|)
  }

  // Diagnostics of the copy

  function ReadFailureText(reason: string): Bytes
  {
    "dd: error reading 'standard input': " + Utf8.Encode(reason) + "\n"
  }

  ghost function ReadErrorText(err: int): Bytes
  {
    if err == 0 then [] else ReadFailureText(C.CLocaleErrnoTextResult(err))
  }

  // A write of a full block and one of a direct or last block are reported differently.
  predicate BufferedFailure(config: Config, writes: seq<Write>)
  {
    !Direct(config) && |writes| > 0 &&
    (!writes[|writes| - 1].final || writes[|writes| - 1].end % config.obs == 0)
  }

  function WriteFailureText(reason: string, buffered: bool): Bytes
  {
    (if buffered then "dd: writing to 'standard output': " else "dd: error writing 'standard output': ") +
    Utf8.Encode(reason) + "\n"
  }

  ghost function WriteErrorOf(err: int, buffered: bool): Bytes
  {
    if err == 0 then [] else WriteFailureText(C.CLocaleErrnoTextResult(err), buffered)
  }

  predicate Closed(file: IOResult<StandardFile>)
  {
    file.Err? && C.IOErrorErrno(file.e) == Errnos.EBADF
  }

  // GNU keeps a byte count among the flags of its input and sets them before it copies, which a closed standard input
  // refuses. `reason` is the text of EBADF.
  function SettingFlagsText(reason: string): Bytes
  {
    "dd: setting flags for 'standard input': " + Utf8.Encode(reason) + "\n"
  }

  // At the end of a copy GNU closes its input and then its output, and a stream that was closed already fails.
  // `reason` is the text of EBADF.
  function ClosingText(stdinFile: IOResult<StandardFile>, stdoutFile: IOResult<StandardFile>, reason: string): Bytes
  {
    if Closed(stdinFile) then "dd: closing input file 'standard input': " + Utf8.Encode(reason) + "\n"
    else if Closed(stdoutFile) then "dd: closing output file 'standard output': " + Utf8.Encode(reason) + "\n"
    else []
  }

  // A run that copies. It prints `warnings`, then what went wrong.
  ghost predicate Copied(
    config: Config, streams: TrustedStreamRequest -> TrustedStreamResult, closing: Bytes, warnings: Bytes,
    preIn: InputState, postIn: InputState, preOut: Bytes, postOut: Bytes, preErr: Bytes, postErr: Bytes, exit: int)
  {
    exists data: Bytes, output: Bytes, records: seq<Block>, ins: seq<InputState>, dc: seq<nat>, writes: seq<Write>,
      outs: seq<Bytes>, oc: seq<nat>, readErr: int, writeErr: int, committed: nat, stderrErr: int ::
      CopyRelation(config, streams, preIn, postIn, preOut, postOut, data, output, records, ins, dc, writes, outs, oc,
                   readErr, writeErr) &&
      Transformed(config, data, output) &&
      StderrWritten(
        preErr, streams, postErr,
        warnings + ReadErrorText(readErr) + WriteErrorOf(writeErr, BufferedFailure(config, writes)) + closing,
        committed, stderrErr) &&
      exit == (if readErr == 0 && writeErr == 0 && closing == [] && stderrErr == 0 then 0 else 1)
  }

  twostate predicate Spec(raw: DdCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    if !raw.mode.Copy? then
      io.stdin() == old(io.stdin()) &&
      Emitted(io, Printed(Utf8.Encode(if raw.mode.Help? then HelpText else VersionText), 0), OnWriteError, exit)
    else
      exists warnings: Bytes, fault: Bytes ::
        Scanned(raw.operands, warnings, fault) &&
        if fault != [] then
          io.stdin() == old(io.stdin()) && Emitted(io, Rejected(warnings + fault, 1), OnWriteError, exit)
        else
          exists refusal: Bytes ::
            Refusal(raw.operands, refusal) &&
            if refusal != [] then
              io.stdin() == old(io.stdin()) && Emitted(io, Rejected(warnings + refusal, 1), OnWriteError, exit)
            else
              exists config: Config ::
                Configured(raw.operands, config) &&
                var stdinFile := C.ObservedStandardFileResultFields(
                                   old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
                var reason := C.CLocaleErrnoTextResult(Errnos.EBADF);
                if config.countBytes && Closed(stdinFile) then
                  io.stdin() == old(io.stdin()) &&
                  Emitted(io, Rejected(warnings + SettingFlagsText(reason), 1), OnWriteError, exit)
                else
                  Copied(
                    config, old(io.trustedStreams()),
                    ClosingText(
                      stdinFile,
                      C.ObservedStandardFileResultFields(
                        old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardOutput),
                      reason),
                    warnings, old(io.stdin()), io.stdin(), old(io.stdout()), io.stdout(), old(io.stderr()),
                    io.stderr(), exit)
  }
}

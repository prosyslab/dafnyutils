include "StatSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module StatSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Quote = StringEscaping
  import Sequences
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CliTypes
  import opened Emission
  import opened StatSchema

  function HelpText(): Bytes
  {
    "Usage: stat [OPTION]... FILE...\n"
    + "Display file or file system status.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -L, --dereference\n"
    + "         follow links\n"
    + "  -f, --file-system\n"
    + "         display file system status instead of file status\n"
    + "      --cached=MODE\n"
    + "         specify how to use cached attributes;\n"
    + "         useful on remote file systems. See MODE below\n"
    + "  -c, --format=FORMAT\n"
    + "         use the specified FORMAT instead of the default;\n"
    + "         output a newline after each use of FORMAT\n"
    + "      --printf=FORMAT\n"
    + "         like --format, but interpret backslash escapes,\n"
    + "         and do not output a mandatory trailing newline;\n"
    + "         if you want a newline, include \\n in FORMAT\n"
    + "  -t, --terse\n"
    + "         print the information in terse form\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "The MODE argument of --cached can be: always, never, or default.\n"
    + "'always' will use cached attributes if available, while\n"
    + "'never' will try to synchronize with the latest attributes, and\n"
    + "'default' will leave it up to the underlying file system.\n"
    + "\n"
    + "The valid format sequences for files (without --file-system):\n"
    + "\n"
    + "  %a   permission bits in octal (see '#' and '0' printf flags)\n"
    + "  %A   permission bits and file type in human readable form\n"
    + "  %b   number of blocks allocated (see %B)\n"
    + "  %B   the size in bytes of each block reported by %b\n"
    + "  %C   SELinux security context string\n"
    + "  %d   device number in decimal (st_dev)\n"
    + "  %D   device number in hex (st_dev)\n"
    + "  %Hd  major device number in decimal\n"
    + "  %Ld  minor device number in decimal\n"
    + "  %f   raw mode in hex\n"
    + "  %F   file type\n"
    + "  %g   group ID of owner\n"
    + "  %G   group name of owner\n"
    + "  %h   number of hard links\n"
    + "  %i   inode number\n"
    + "  %m   mount point\n"
    + "  %n   file name\n"
    + "  %N   quoted file name with dereference if symbolic link\n"
    + "  %o   optimal I/O transfer size hint\n"
    + "  %s   total size, in bytes\n"
    + "  %r   device type in decimal (st_rdev)\n"
    + "  %R   device type in hex (st_rdev)\n"
    + "  %Hr  major device type in decimal, for character/block device special files\n"
    + "  %Lr  minor device type in decimal, for character/block device special files\n"
    + "  %t   major device type in hex, for character/block device special files\n"
    + "  %T   minor device type in hex, for character/block device special files\n"
    + "  %u   user ID of owner\n"
    + "  %U   user name of owner\n"
    + "  %w   time of file birth, human-readable; - if unknown\n"
    + "  %W   time of file birth, seconds since Epoch; 0 if unknown\n"
    + "  %x   time of last access, human-readable\n"
    + "  %X   time of last access, seconds since Epoch\n"
    + "  %y   time of last data modification, human-readable\n"
    + "  %Y   time of last data modification, seconds since Epoch\n"
    + "  %z   time of last status change, human-readable\n"
    + "  %Z   time of last status change, seconds since Epoch\n"
    + "\n"
    + "Valid format sequences for file systems:\n"
    + "\n"
    + "  %a   free blocks available to non-superuser\n"
    + "  %b   total data blocks in file system\n"
    + "  %c   total file nodes in file system\n"
    + "  %d   free file nodes in file system\n"
    + "  %f   free blocks in file system\n"
    + "  %i   file system ID in hex\n"
    + "  %l   maximum length of filenames\n"
    + "  %n   file name\n"
    + "  %s   block size (for faster transfers)\n"
    + "  %S   fundamental block size (for block counts)\n"
    + "  %t   file system type in hex\n"
    + "  %T   file system type in human readable form\n"
    + "\n"
    + "--terse is equivalent to the following FORMAT:\n"
    + "    %n %s %b %f %u %g %D %i %h %t %T %X %Y %Z %W %o\n"
    + "--terse --file-system is equivalent to the following FORMAT:\n"
    + "    %n %i %l %t %s %S %b %f %a %c %d\n"
    + "\n"
    + "Your shell may have its own version of stat, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/stat>\n"
    + "or available locally via: info '(coreutils) stat invocation'\n"
  }

  function VersionText(): Bytes
  {
    "stat (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Michael Meskes.\n"
  }

  const OnWriteError := OutputFailure("stat: write error", 1, AtExit)

  function MissingOperandText(): Bytes
  {
    "stat: missing operand\n" + CliText.TryHelpText("stat")
  }

  // GNU quotes the file name as the shell needs it (quoteaf).
  function CannotText(quoted: Bytes, reason: string): Bytes
  {
    "stat: cannot statx " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  function InvalidDirectiveText(directive: Bytes): Bytes
  {
    "stat: " + Quote.SpecLocaleQuoteBytes(directive) + ": invalid directive\n"
  }

  // ---- FORMAT

  // GNU reads the bytes of FORMAT as a row of pieces. A piece is a byte other than '%', which stands for
  // itself, or a directive: '%', then printf flags, a field width and a precision, then the conversion.
  datatype Piece = Piece(prefix: Bytes, conversion: Bytes)

  function Written(piece: Piece): Bytes
  {
    piece.prefix + piece.conversion
  }

  predicate Digit(byte: RawByte)
  {
    '0' <= byte <= '9'
  }

  // Flags, a width and a precision, each of which may be missing: after '.' only digits follow, and after
  // a digit from 1 to 9, which starts the width, no further flag does.
  predicate Modifiers(text: Bytes)
  {
    (forall i | 0 <= i < |text| :: text[i] in "'-+ #I." || Digit(text[i])) &&
    forall i, j | 0 <= i < j < |text| ::
      (text[i] == '.' ==> Digit(text[j])) && ('1' <= text[i] <= '9' ==> Digit(text[j]) || text[j] == '.')
  }

  // `piece` as GNU reads it when the bytes `rest` follow it.
  predicate IsPiece(piece: Piece, rest: Bytes)
  {
    if piece.prefix == [] then |piece.conversion| == 1 && piece.conversion != "%"
    else
      piece.prefix[0] == '%' && Modifiers(piece.prefix[1..]) &&
      if piece.conversion == [] then rest == []
      else
        // The modifiers are as long as they can be.
        !Modifiers(piece.prefix[1..] + [piece.conversion[0]]) &&
        // 'H' and 'L' take a following 'd' or 'r' with them.
        if |piece.conversion| == 2 then piece.conversion[0] in "HL" && piece.conversion[1] in "dr"
        else |piece.conversion| == 1 && (piece.conversion[0] in "HL" ==> rest == [] || rest[0] !in "dr")
  }

  // `piece` stands in `format` from `start` to `end`.
  predicate PieceAt(format: Bytes, piece: Piece, start: nat, end: nat)
  {
    start <= end <= |format| && format[start..end] == Written(piece) && IsPiece(piece, format[end..])
  }

  // `pieces` is `format` cut at the positions `cuts`.
  ghost predicate CutAt(format: Bytes, pieces: seq<Piece>, cuts: seq<nat>)
  {
    |cuts| == |pieces| + 1 && cuts[0] == 0 && cuts[|pieces|] == |format| &&
    forall i | 0 <= i < |pieces| :: PieceAt(format, pieces[i], cuts[i], cuts[i + 1])
  }

  // The conversions that GNU knows and the benchmark leaves out: names, types, SELinux, device numbers of
  // device files, birth time and readable times.
  const LeftOutConversions: seq<Bytes> :=
    ["A", "C", "F", "G", "Hd", "Hr", "Ld", "Lr", "m", "n", "N", "r", "R", "t", "T", "U", "w", "W", "x", "y", "z"]

  // The conversions that the benchmark prints, without flags, width and precision.
  const PrintedConversions: seq<Bytes> := ["a", "b", "B", "d", "D", "f", "g", "h", "i", "o", "s", "u", "X", "Y", "Z"]

  predicate LeftOut(piece: Piece)
  {
    piece.prefix != [] &&
    (piece.conversion in LeftOutConversions || (piece.prefix != "%" && piece.conversion in PrintedConversions))
  }

  // "%%" is a '%'; anything between the two, or a FORMAT that ends inside a directive, is an error.
  predicate Refused(piece: Piece)
  {
    piece.prefix != [] && piece.prefix != "%" && (piece.conversion == [] || piece.conversion == "%")
  }

  // `stop` is the first directive that GNU refuses or that the benchmark leaves out, |pieces| if there is none.
  ghost predicate FirstStop(pieces: seq<Piece>, stop: nat)
  {
    stop <= |pieces| &&
    (forall i | 0 <= i < stop :: !LeftOut(pieces[i]) && !Refused(pieces[i])) &&
    (stop < |pieces| ==> LeftOut(pieces[stop]) || Refused(pieces[stop]))
  }

  // ---- What one FILE prints

  function Digits(value: nat, base: nat): string
    requires 2 <= base <= 16
  {
    if value < base then ["0123456789abcdef"[value]]
    else Digits(value / base, base) + ["0123456789abcdef"[value % base]]
  }

  function Hex(value: int): string
  {
    if value < 0 then "-" + Digits(-value, 16) else Digits(value, 16)
  }

  // st_mode: the bits of the file type and the permission bits.
  function RawMode(status: FileStatus): nat
  {
    var kind :=
      match status.kind
      case RegularKind => 32768
      case DirectoryKind => 16384
      case SymlinkKind => 40960
      case BlockDeviceKind => 24576
      case CharacterDeviceKind => 8192
      case FifoKind => 4096
      case SocketKind => 49152;
    kind + status.mode as int
  }

  // What a conversion other than "%%" prints. GNU prints '?' for a conversion that it does not know.
  function Field(conversion: Bytes, status: FileStatus): string
  {
    if conversion == "a" then Digits(status.mode as int, 8)
    else if conversion == "b" then Decimal.NatText(status.storage.allocatedBlocks)
    else if conversion == "B" then Decimal.NatText(STAT_BLOCK_BYTES)
    else if conversion == "d" then Decimal.IntText(status.hostKey.device)
    else if conversion == "D" then Hex(status.hostKey.device)
    else if conversion == "f" then Digits(RawMode(status), 16)
    else if conversion == "g" then Decimal.NatText(status.ownership.gid)
    else if conversion == "h" then Decimal.NatText(status.linkCount)
    else if conversion == "i" then Decimal.IntText(status.hostKey.inode)
    else if conversion == "o" then Decimal.NatText(status.storage.preferredIoBlockBytes)
    else if conversion == "s" then Decimal.NatText(status.storage.size)
    else if conversion == "u" then Decimal.NatText(status.ownership.uid)
    else if conversion == "X" then Decimal.IntText(status.times.atimeSec)
    else if conversion == "Y" then Decimal.IntText(status.times.mtimeSec)
    else if conversion == "Z" then Decimal.IntText(status.times.ctimeSec)
    else "?"
  }

  function PieceText(piece: Piece, status: FileStatus): Bytes
  {
    if piece.prefix == [] then piece.conversion
    else if piece.conversion == [] || piece.conversion == "%" then "%"
    else Utf8.Encode(Field(piece.conversion, status))
  }

  function PieceTexts(pieces: seq<Piece>, status: FileStatus): seq<Bytes>
  {
    seq(|pieces|, i requires 0 <= i < |pieces| => PieceText(pieces[i], status))
  }

  // The answer of some status call on `path` in the file system `fs`.
  ghost predicate StatusOf(
    observations: StatusTimeObservations, failures: NativeFailureRequest -> int, fs: FileSystem,
    path: Path, follow: bool, answer: IOResult<FileStatus>)
  {
    exists ordinal: nat, next: nat ::
      C.GetFileStatusSpec(observations, failures, ordinal, next, fs, path, follow,
                          answer.Ok?, C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer))
  }

  // A FILE without a status gets a diagnostic. Otherwise FORMAT is printed up to its end and a newline
  // follows, or up to the directive at `stop`, which ends the run.
  ghost function FileParts(path: Path, pieces: seq<Piece>, stop: nat, answer: IOResult<FileStatus>): seq<Part>
    requires stop <= |pieces|
  {
    match answer
    case Err(_) =>
      [Diag(CannotText(C.QuoteafPathResult(path), C.CLocaleErrnoTextResult(C.ResultErrno(answer))))]
    case Ok(status) =>
      var text := Sequences.Concat(PieceTexts(pieces[..stop], status));
      if stop == |pieces| then [Out(text + "\n")]
      else [Out(text), Diag(InvalidDirectiveText(Written(pieces[stop])))]
  }

  // The FILEs are handled in the order of the command line. `answers` holds the status of every FILE that
  // the run reaches: all of them, unless a refused directive ends it at the first FILE with a status.
  ghost predicate Listed(
    files: seq<Path>, pieces: seq<Piece>, stop: nat, follow: bool,
    observations: StatusTimeObservations, failures: NativeFailureRequest -> int, fs: FileSystem, report: Report)
    requires stop <= |pieces|
  {
    exists answers: seq<IOResult<FileStatus>> ::
      |answers| <= |files| &&
      (forall i | 0 <= i < |answers| :: StatusOf(observations, failures, fs, files[i], follow, answers[i])) &&
      (if stop == |pieces| then |answers| == |files|
       else
         (forall i | 0 <= i < |answers| - 1 :: answers[i].Err?) &&
         (|answers| == |files| || (answers != [] && answers[|answers| - 1].Ok?))) &&
      report ==
      Report(
        Sequences.Concat(
          seq(|answers|, i requires 0 <= i < |answers| => FileParts(files[i], pieces, stop, answers[i]))),
        if stop < |pieces| || (exists i | 0 <= i < |answers| :: answers[i].Err?) then 1 else 0)
  }

  // ---- QUOTING_STYLE

  // The words that QUOTING_STYLE may hold, or abbreviate without doubt.
  const QuotingStyles: seq<(string, string)> :=
    [("literal", "literal"), ("shell", "shell"), ("shell-always", "shell-always"),
     ("shell-escape", "shell-escape"), ("shell-escape-always", "shell-escape-always"), ("c", "c"),
     ("c-maybe", "c-maybe"), ("escape", "escape"), ("locale", "locale"), ("clocale", "clocale")]

  predicate HoldsPercentN(format: string)
  {
    exists i | 0 <= i < |format| - 1 :: format[i] == '%' && format[i + 1] == 'N'
  }

  // GNU reads QUOTING_STYLE for a FORMAT that holds "%N", also inside "%%N", and warns about a value that
  // it does not know.
  function QuotingWarning(format: string, env: C.Environment): seq<Part>
  {
    if HoldsPercentN(format) && "QUOTING_STYLE" in env &&
       !CliText.MatchWord(env["QUOTING_STYLE"], QuotingStyles).WordMatched?
    then
      [Diag("stat: ignoring invalid value of environment variable QUOTING_STYLE: " +
            Quote.SpecLocaleQuoteBytes(Utf8.Encode(env["QUOTING_STYLE"])) + "\n")]
    else []
  }

  // ---- The run

  // A run with operands and a FORMAT. A left-out directive or the operand "-", which stands for standard
  // input, refuses the whole run.
  ghost predicate Formatted(
    format: string, raw: StatCmdRaw, env: C.Environment,
    observations: StatusTimeObservations, failures: NativeFailureRequest -> int, fs: FileSystem, report: Report)
  {
    exists pieces: seq<Piece>, cuts: seq<nat>, stop: nat ::
      CutAt(Utf8.Encode(format), pieces, cuts) && FirstStop(pieces, stop) &&
      if stop < |pieces| && LeftOut(pieces[stop]) then
        report == Rejected(
          CliText.NotSupportedText("stat", "directive '" + Written(pieces[stop]) + "'"), 1)
      else if "-" in raw.operands then
        report == Rejected(CliText.NotSupportedText("stat", "operand '-'"), 1)
      else
        exists listing: Report ::
          Listed(raw.operands, pieces, stop, raw.followSymlink, observations, failures, fs, listing) &&
          report == Report(QuotingWarning(format, env) + listing.parts, listing.exit)
  }

  twostate predicate PreparedSpec(raw: StatCmdRaw, io: BenchIO.IO, report: Report)
    reads io.statusObservationsRegion
  {
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.operands == [] then report == Rejected(MissingOperandText(), 1)
      else if raw.format.None? then
        report == Rejected(CliText.NotSupportedText("stat", "output without '--format'"), 1)
      else
        Formatted(raw.format.value, raw, old(io.env()), io.statusObservations(),
                  old(io.trustedNativeFailures()), old(io.fs()), report)
  }

  twostate predicate Spec(raw: StatCmdRaw, io: BenchIO.IO, exit: int)
    reads io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}

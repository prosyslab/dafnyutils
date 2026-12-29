include "../../../core/CliTypes.dfy"
include "../../../core/CliText.dfy"

module CpSchema {
  import opened CliTypes
  import CliText

  datatype Update = UpdateAll | UpdateNone | UpdateNoneFail | UpdateOlder

  // What the last --update or -u said.
  datatype UpdateChoice = UpdateNotGiven | UpdateWithoutValue | UpdateValue(update: Update)

  datatype Attribute = AttrMode | AttrTimestamps | AttrOwnership | AttrLinks | AttrContext | AttrXattr | AttrAll

  // The options that change which attributes are kept, in command-line order.
  datatype Preservation =
    | PreserveDefault                              // --preserve without a value
    | Preserve(attributes: seq<Attribute>)
    | NoPreserve(attributes: seq<Attribute>)
    | PreserveLinksOnly                            // -d

  // Which symbolic links in a SOURCE are followed. DerefUnsaid: no option said.
  datatype Dereference = DerefUnsaid | DerefNever | DerefCommandLine | DerefAlways

  datatype CpMode =
    | ModeRun
    | ModeHelp
    | ModeVersion
    | ModeManyTargets                              // a second -t
    | ModeInvalidUpdate(text: string)
    | ModeInvalidPreserve(text: string)
    | ModeInvalidNoPreserve(text: string)
    | ModeInvalidSparse(text: string)
    | ModeInvalidReflink(text: string)
    | ModeUnsupported(option: string)              // --sparse or --reflink with a value that GNU accepts

  datatype CpCmdRaw = CpCmdRaw(
    mode: CpMode,
    operands: seq<string>,
    targetDirectory: OptionalString,
    noTargetDirectory: bool,
    recursive: bool,
    dereference: Dereference,
    force: bool,
    noClobber: bool,
    verbose: bool,
    removeDestination: bool,
    link: bool,
    symbolicLink: bool,
    attributesOnly: bool,
    copyContents: bool,
    parents: bool,
    oneFileSystem: bool,
    keepDirectorySymlink: bool,
    stripTrailingSlashes: bool,
    preservations: seq<Preservation>,
    update: UpdateChoice,
    backup: bool,
    backupControl: OptionalString,
    suffix: OptionalString)

  function UpdateWords(): seq<(string, Update)>
  {
    [("all", UpdateAll), ("none", UpdateNone), ("none-fail", UpdateNoneFail), ("older", UpdateOlder)]
  }

  function AttributeWords(): seq<(string, Attribute)>
  {
    [("mode", AttrMode), ("timestamps", AttrTimestamps), ("ownership", AttrOwnership), ("links", AttrLinks),
     ("context", AttrContext), ("xattr", AttrXattr), ("all", AttrAll)]
  }

  function SparseWords(): seq<(string, int)>
  {
    [("never", 0), ("auto", 1), ("always", 2)]
  }

  function ReflinkWords(): seq<(string, int)>
  {
    [("auto", 0), ("always", 1), ("never", 2)]
  }

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          UnsupportedOption(['a'], ["archive"], NoArg),
                          OptionDecl("cp.attributes-only", [], ["attributes-only"], NoArg),
                          OptionDecl("cp.backup", [], ["backup"], OptArg),
                          OptionDecl("cp.b", ['b'], [], NoArg),
                          OptionDecl("cp.copy-contents", [], ["copy-contents"], NoArg),
                          UnsupportedOption([], ["debug"], NoArg),
                          OptionDecl("cp.d", ['d'], [], NoArg),
                          OptionDecl("cp.dereference", ['L'], ["dereference"], NoArg),
                          OptionDecl("cp.force", ['f'], ["force"], NoArg),
                          UnsupportedOption(['i'], ["interactive"], NoArg),
                          OptionDecl("cp.H", ['H'], [], NoArg),
                          OptionDecl("cp.link", ['l'], ["link"], NoArg),
                          OptionDecl("cp.no-clobber", ['n'], ["no-clobber"], NoArg),
                          OptionDecl("cp.no-dereference", ['P'], ["no-dereference"], NoArg),
                          OptionDecl("cp.no-preserve", [], ["no-preserve"], ReqArg),
                          OptionDecl("cp.no-target-directory", ['T'], ["no-target-directory"], NoArg),
                          OptionDecl("cp.one-file-system", ['x'], ["one-file-system"], NoArg),
                          OptionDecl("cp.parents", [], ["parents", "path"], NoArg),
                          UnsupportedOption(['p'], [], NoArg),
                          OptionDecl("cp.preserve", [], ["preserve"], OptArg),
                          OptionDecl("cp.recursive", ['R', 'r'], ["recursive"], NoArg),
                          OptionDecl("cp.remove-destination", [], ["remove-destination"], NoArg),
                          OptionDecl("cp.sparse", [], ["sparse"], ReqArg),
                          OptionDecl("cp.reflink", [], ["reflink"], OptArg),
                          OptionDecl("cp.strip-trailing-slashes", [], ["strip-trailing-slashes"], NoArg),
                          OptionDecl("cp.suffix", ['S'], ["suffix"], ReqArg),
                          OptionDecl("cp.symbolic-link", ['s'], ["symbolic-link"], NoArg),
                          OptionDecl("cp.target-directory", ['t'], ["target-directory"], ReqArg),
                          OptionDecl("cp.update", [], ["update"], OptArg),
                          OptionDecl("cp.u", ['u'], [], NoArg),
                          OptionDecl("cp.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("cp.keep-directory-symlink", [], ["keep-directory-symlink"], NoArg),
                          UnsupportedOption([], ["context"], OptArg),
                          UnsupportedOption(['Z'], [], NoArg),
                          OptionDecl("cp.help", [], ["help"], NoArg, Exits),
                          OptionDecl("cp.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The words of a comma-separated attribute list up to the first one that is not an attribute.
  // `invalid` is that word.
  method ReadAttributes(list: string) returns (attributes: seq<Attribute>, invalid: OptionalString)
  {
    attributes := [];
    var start := 0;
    var end := 0;
    while end <= |list|
      invariant 0 <= start <= end <= |list| + 1
      decreases |list| + 1 - end
    {
      if end == |list| || list[end] == ',' {
        var word := list[start..end];
        var matched := CliText.MatchWord(word, AttributeWords());
        if !matched.WordMatched? {
          return attributes, Some(word);
        }
        attributes := attributes + [matched.meaning];
        start := end + 1;
        end := end + 1;
      } else {
        end := end + 1;
      }
    }
    invalid := None;
  }

  // The options are read in order. A second -t and a value that GNU rejects while it reads the options end
  // the reading; so do --help and --version, which are the last recorded options.
  method Decode(parsed: ParsedArgs) returns (raw: CpCmdRaw)
  {
    raw := CpCmdRaw(ModeRun, parsed.positionals, None, false, false, DerefUnsaid, false, false, false, false,
                    false, false, false, false, false, false, false, false, [], UpdateNotGiven, false, None, None);
    var leftOut: OptionalString := None;
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      var value := if option.value.Some? then option.value.value else "";
      if option.key == "cp.help" { raw := raw.(mode := ModeHelp); return; }
      if option.key == "cp.version" { raw := raw.(mode := ModeVersion); return; }
      if option.key == "cp.attributes-only" { raw := raw.(attributesOnly := true); }
      if option.key == "cp.backup" || option.key == "cp.b" { raw := raw.(backup := true); }
      if option.key == "cp.backup" && option.value.Some? { raw := raw.(backupControl := option.value); }
      if option.key == "cp.copy-contents" { raw := raw.(copyContents := true); }
      if option.key == "cp.d" {
        raw := raw.(dereference := DerefNever, preservations := raw.preservations + [PreserveLinksOnly]);
      }
      if option.key == "cp.dereference" { raw := raw.(dereference := DerefAlways); }
      if option.key == "cp.force" { raw := raw.(force := true); }
      if option.key == "cp.H" { raw := raw.(dereference := DerefCommandLine); }
      if option.key == "cp.link" { raw := raw.(link := true); }
      if option.key == "cp.no-clobber" { raw := raw.(noClobber := true); }
      if option.key == "cp.no-dereference" { raw := raw.(dereference := DerefNever); }
      if option.key == "cp.no-preserve" {
        var attributes, invalid := ReadAttributes(value);
        if invalid.Some? { raw := raw.(mode := ModeInvalidNoPreserve(invalid.value)); return; }
        raw := raw.(preservations := raw.preservations + [NoPreserve(attributes)]);
      }
      if option.key == "cp.no-target-directory" { raw := raw.(noTargetDirectory := true); }
      if option.key == "cp.one-file-system" { raw := raw.(oneFileSystem := true); }
      if option.key == "cp.parents" { raw := raw.(parents := true); }
      if option.key == "cp.preserve" {
        if option.value.None? {
          raw := raw.(preservations := raw.preservations + [PreserveDefault]);
        } else {
          var attributes, invalid := ReadAttributes(value);
          if invalid.Some? { raw := raw.(mode := ModeInvalidPreserve(invalid.value)); return; }
          raw := raw.(preservations := raw.preservations + [Preserve(attributes)]);
        }
      }
      if option.key == "cp.recursive" { raw := raw.(recursive := true); }
      if option.key == "cp.remove-destination" { raw := raw.(removeDestination := true); }
      if option.key == "cp.sparse" {
        if !CliText.MatchWord(value, SparseWords()).WordMatched? {
          raw := raw.(mode := ModeInvalidSparse(value));
          return;
        }
        if leftOut.None? { leftOut := Some("--sparse"); }
      }
      if option.key == "cp.reflink" {
        if option.value.Some? && !CliText.MatchWord(value, ReflinkWords()).WordMatched? {
          raw := raw.(mode := ModeInvalidReflink(value));
          return;
        }
        if leftOut.None? { leftOut := Some("--reflink"); }
      }
      if option.key == "cp.strip-trailing-slashes" { raw := raw.(stripTrailingSlashes := true); }
      if option.key == "cp.suffix" { raw := raw.(backup := true, suffix := option.value); }
      if option.key == "cp.symbolic-link" { raw := raw.(symbolicLink := true); }
      if option.key == "cp.target-directory" {
        if raw.targetDirectory.Some? { raw := raw.(mode := ModeManyTargets); return; }
        raw := raw.(targetDirectory := option.value);
      }
      if option.key == "cp.update" {
        if option.value.None? {
          raw := raw.(update := UpdateWithoutValue);
        } else {
          var matched := CliText.MatchWord(value, UpdateWords());
          if !matched.WordMatched? { raw := raw.(mode := ModeInvalidUpdate(value)); return; }
          raw := raw.(update := UpdateValue(matched.meaning));
        }
      }
      if option.key == "cp.u" { raw := raw.(update := UpdateWithoutValue); }
      if option.key == "cp.verbose" { raw := raw.(verbose := true); }
      if option.key == "cp.keep-directory-symlink" { raw := raw.(keepDirectorySymlink := true); }
    }
    // A left-out option is reported only when the options end.
    if leftOut.Some? { raw := raw.(mode := ModeUnsupported(leftOut.value)); }
  }
}

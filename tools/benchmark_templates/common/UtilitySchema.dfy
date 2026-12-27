include "{{CORE_PREFIX}}CliTypes.dfy"

module {{CLASS_NAME}}Schema {
  import CliTypes

  // TODO: replace this wrapper with the task's decoded command fields.
  datatype {{CLASS_NAME}}CmdRaw = {{CLASS_NAME}}CmdRaw(parsed: CliTypes.ParsedArgs)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    // TODO: declare every option of the GNU utility in the order of its `longopts`. Use
    // CliTypes.UnsupportedOption for a valid option that the benchmark leaves out.
    assert false;
    schema := CliTypes.CliSchema([]);
  }

  method Decode(parsed: CliTypes.ParsedArgs) returns (raw: {{CLASS_NAME}}CmdRaw)
  {
    raw := {{CLASS_NAME}}CmdRaw(parsed);
  }
}

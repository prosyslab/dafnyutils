include "World.dfy"

module SecurityModel {
  import opened BenchWorld

  // Permission checks use filesystem IDs, supplementary groups, and capabilities.
  // Access/default ACLs, additional LSM restrictions, and grpid mounts need separate models.
  datatype FilesystemSecurityContext = FilesystemSecurityContext(
    fsuid: nat,
    fsgid: nat,
    supplementaryGroups: set<nat>,
    dacOverride: bool,
    dacReadSearch: bool,
    fowner: bool,
    fsetid: bool
  )
}

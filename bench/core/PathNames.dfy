include "Decimal.dfy"

// Parts of a path as text, without looking at the file system.
module PathNames {
  import Decimal

  predicate SlashesOnly(text: string)
  {
    forall i | 0 <= i < |text| :: text[i] == '/'
  }

  // `path` is `parent`, then the last component `name`, then slashes. `parent` is empty or ends in a slash.
  // Exactly the paths with a character other than a slash can be split like this, and only in one way.
  ghost predicate LastComponentSplit(path: string, parent: string, name: string, trailing: string)
  {
    path == parent + name + trailing &&
    (parent == "" || parent[|parent| - 1] == '/') &&
    name != "" && '/' !in name &&
    SlashesOnly(trailing)
  }

  // The result of gnulib base_name with trailing slashes removed, as basename(1) prints it.
  ghost predicate BasenameRelation(path: string, base: string)
  {
    if path == "" then base == ""
    else if SlashesOnly(path) then base == "/"
    else exists parent: string, trailing: string :: LastComponentSplit(path, parent, base, trailing)
  }

  // The result of gnulib dir_name, as dirname(1) prints it.
  ghost predicate DirnameRelation(path: string, dir: string)
  {
    if path == "" then dir == "."
    else if SlashesOnly(path) then dir == "/"
    else
      exists parent: string, name: string, trailing: string ::
        LastComponentSplit(path, parent, name, trailing) &&
        if parent == "" then dir == "."
        else if SlashesOnly(parent) then dir == "/"
        else WithoutTrailingSlashes(parent, dir)
  }

  // `trimmed` is `path` without all the slashes at its end, for a path with another character.
  ghost predicate WithoutTrailingSlashes(path: string, trimmed: string)
  {
    trimmed <= path && SlashesOnly(path[|trimmed|..]) &&
    trimmed != "" && trimmed[|trimmed| - 1] != '/'
  }

  // The name of backup number `index` that --backup=numbered makes for `target`.
  function NumberedBackupPath(target: string, index: nat): string
  {
    target + ".~" + Decimal.NatText(index) + "~"
  }
}

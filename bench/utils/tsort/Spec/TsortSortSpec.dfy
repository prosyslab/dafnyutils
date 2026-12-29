include "../../../core/World.dfy"

// The order of the names and the relations of a graph.
module TsortSortSpec {
  import BenchWorld

  // The order of strcmp on byte strings.
  function BytesLe(a: BenchWorld.Bytes, b: BenchWorld.Bytes): bool
    decreases |a| + |b|
  {
    |a| == 0 || (|b| > 0 &&
                 (a[0] < b[0] || (a[0] == b[0] && BytesLe(a[1..], b[1..]))))
  }

  // A relation is a place in the list of successors of a name.
  ghost function Edges(graph: map<BenchWorld.Bytes, seq<BenchWorld.Bytes>>): set<(BenchWorld.Bytes, nat)>
  {
    set source: BenchWorld.Bytes, index: nat |
      source in graph.Keys && index < |graph[source]| :: (source, index)
  }
}

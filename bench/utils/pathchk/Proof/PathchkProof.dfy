include "../Spec/PathchkSpec.dfy"

module PathchkProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened PathchkSchema
  import opened PathchkSpec

  // Two components that share a byte are the same component.
  lemma ComponentUnique(data: Bytes, start: int, end: int, a: int, b: int)
    requires Component(data, start, end) && Component(data, a, b)
    requires start <= a < end
    ensures a == start && b == end
  {
    if a > start {
      assert data[a - 1] == data[start..end][a - 1 - start];
    }
    if b < end {
      assert data[b] == data[start..end][b - start];
    }
    if end < b {
      assert data[end] == data[a..b][end - a];
    }
  }

  // A line that holds for the calls of a shorter interval holds for every interval around it.
  lemma NameLineLater(
    raw: PathchkCmdRaw, path: string, fs: FileSystem, times: StatusTimeObservations,
    failures: NativeFailureRequest -> int, first: nat, last: nat, wider: nat, end: nat, line: Bytes)
    requires NameLine(raw, path, fs, times, failures, first, last, line)
    requires wider <= first && last <= end
    ensures NameLine(raw, path, fs, times, failures, wider, end, line)
  {
    var data := Utf8.Encode(path);
    if !(raw.extra && LeadingHyphen(data)) && !((raw.basic || raw.extra) && data == []) && !raw.basic {
      var err: int :| Lstat(fs, times, failures, first, last, path, err) && HostLine(path, err, line);
      var call: nat, status: FileStatus :|
        first <= call < last && LstatCall(fs, times, failures, call, path, status, err);
      assert Lstat(fs, times, failures, wider, end, path, err);
    }
  }

  twostate lemma ReportImpliesSpec(raw: PathchkCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}

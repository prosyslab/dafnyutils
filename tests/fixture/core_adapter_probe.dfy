include "../../bench/core/IO.dfy"

// Native probe of the core adapter, built without verification by
// tests/integration/test_core_adapter.py.
module CoreAdapterProbe {
  import opened BenchWorld
  import opened Results
  import BenchIO
  import C = IOContract

  function Digits(n: nat): string
    decreases n
  {
    if n < 10 then [('0' as int + n) as char] else Digits(n / 10) + [('0' as int + n % 10) as char]
  }

  function Errno(error: IOError): string
  {
    var errno := C.IOErrorErrno(error);
    if errno < 0 then "negative" else Digits(errno)
  }

  // Lists a directory until the first failure and then reads once more.
  method List(io: BenchIO.IO, path: string)
    decreases *
  {
    var dir := io.OpenDir(path, false);
    if dir.Err? {
      print "open ", Errno(dir.e), "\n";
      return;
    }
    while true
      decreases *
    {
      var read := io.ReadDir(dir.v);
      if read.Err? {
        print "err ", Errno(read.e), "\n";
        var again := io.ReadDir(dir.v);
        print "again ", (if again.Err? then Errno(again.e) else "ok"), "\n";
        return;
      }
      if read.v.DirectoryEnd? {
        print "end\n";
        return;
      }
      print "name ", read.v.name, "\n";
    }
  }

  // Writes, waits for the end of stdin and writes again; reports on stderr.
  method WriteTwice(io: BenchIO.IO)
    decreases *
  {
    var first := io.WriteStdout("a");
    var told := io.WriteStderr("first " + (if first.Err? then Errno(first.e) else "ok") + "\n");
    var waited := io.ReadStdin();
    var second := io.WriteStdout("b");
    told := io.WriteStderr("second " + (if second.Err? then Errno(second.e) else "ok") + "\n");
  }

  method {:main} Main(args: seq<string>)
    decreases *
  {
    var io := BenchIO.Process();
    if |args| == 3 && args[1] == "list" {
      List(io, args[2]);
    } else if |args| == 3 && args[1] == "link" {
      var target := io.ReadLink(args[2]);
      print (if target.Err? then "err " + Errno(target.e) else "target " + target.v), "\n";
    } else if |args| == 2 && args[1] == "cwd" {
      var cwd := io.GetCwd();
      print (if cwd.Err? then "err " + Errno(cwd.e) else "cwd " + cwd.v), "\n";
    } else if |args| == 2 && args[1] == "write" {
      WriteTwice(io);
    }
  }
}

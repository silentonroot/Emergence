module

public import Emergence.F7Scale6.Data0
public import Emergence.F7Scale6.Data1
public import Emergence.F7Scale6.Data2
public import Emergence.F7Scale6.Data3
public import Emergence.F7Scale6.Data4
public import Emergence.F7Scale6.Data5
public import Emergence.F7Scale6.Data6
public import Emergence.F7Scale6.Data7

@[expose] public section
namespace Emergence.F7.Scale6

def rootCert : CertTrie :=
  .node (.node (.node sub0 sub1) (.node sub2 sub3))
        (.node (.node sub4 sub5) (.node sub6 sub7))

end Emergence.F7.Scale6

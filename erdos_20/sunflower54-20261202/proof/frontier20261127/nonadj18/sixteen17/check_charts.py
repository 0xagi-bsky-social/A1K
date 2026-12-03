"""Validate the complete rooted support catalogue independently of the trace or price census."""
import sys
from collections import Counter
import independent as test
def only(first,shared,near,far,charts,raw,receipts):
    summary=raw.read_text().splitlines()[-1].split()
    assert summary[0]=='summary' and len(charts)==int(summary[5])
    assert len(charts)*len(near)*len(far)==int(summary[7])
    return Counter(roles=1,boards=len(charts),layouts=int(summary[7]))
if __name__=='__main__':
    test.import_seventeen()
    test.inspect_case=only
    for a in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(37)):test.anchored(a)

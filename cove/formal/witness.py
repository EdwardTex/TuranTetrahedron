"""Generate *untrusted* isomorphism witnesses using the pinned cataloguer."""
from pathlib import Path
import sys
path=Path(sys.argv[1])
s=(path/'src/build_n7_catalog.cpp').read_text().split('    recurse(recurse, 0);')[0]
assert s.count('if (nm < best) best = nm;')==2
s=s.replace('inline uint64_t canon7_exact(uint64_t m)','inline uint64_t canon7_exact(uint64_t m, int* image)')
s=s[::-1].replace('if (nm < best) best = nm;'[::-1],'if (nm < best) { best = nm; std::copy(invp,invp+7,image); }'[::-1],1)[::-1]
Path("hints.cpp").write_text(s+'''
    recurse(recurse, 0);
    return best;
}
#include "witness.hpp"
''')

from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'marked_spectra.cpp').read_text().replace('struct Star{','#include "assignment_bounds.hpp"\nstruct Star{').replace('/marked_profiles_','/assigned_profiles_')
a=s.index('            for(int i:s){auto& x=S[i];upperD');b=s.index('            vector<char> active',a)
s=s[:a]+'''            int mx[19][10];for(auto& h:mx)fill(h,h+10,-100000);
            for(int i:s){auto& x=S[i];mx[x.type][x.grade]=max(mx[x.type][x.grade],x.w);}
            AssignmentBounds uncharged(counts,P,mx);int up=uncharged.optimum;
            if(up<12228){eliminated=true;break;}int delta=(up-12210)/6;if(!(delta%2))--delta;
            erase_if(s,[&](int i){auto& x=S[i];return uncharged.rest[x.type][x.grade]+x.w<12228;});
'''+s[b:]
a=s.index('            upperD.fill(-100000);');b=s.index('            if(int(s.size())==sz',a)
s=s[:a]+'''            for(auto& h:mx)fill(h,h+10,-100000);
            for(int i:s){auto& x=S[i];int w=2*x.w-3*cost[i];mx[x.type][x.grade]=max(mx[x.type][x.grade],w);}
            AssignmentBounds centered(counts,P,mx);if(centered.optimum<24420){eliminated=true;break;}
            erase_if(s,[&](int i){auto& x=S[i];return centered.rest[x.type][x.grade]+2*x.w-3*cost[i]<24420;});
'''+s[b:]
(p/'marked_assignment.cpp').write_text(s)

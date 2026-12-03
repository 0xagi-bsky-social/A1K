"""Second-order ordinary and anonymous trace measures for all eleven complete seventeen-links."""
from pathlib import Path
from itertools import combinations
from functools import cache
import sys,types,json
H=Path(__file__).resolve().parent;TOP=H.parents[1]/'single18';sys.path.insert(0,str(TOP));from nine_nine import OLD,replay_no20
import generic_flags as gen,turan_flags,external_corner,discovery
def load(idx,check,ext,small,N):
    F=tuple(map(int,(H.parent/f'first_{idx}.txt').read_text().split()));assert len(F)==17
    n=max(F).bit_length();one=63;two=((1<<n)-1)^63
    def once(s,a,b):
        assert s.count(a)==1,(a,s.count(a));return s.replace(a,b)
    def consistent(root,items,limit,put):
        for side in (one,two):
            L=[i for i in range(n) if side>>i&1];pairs={sum(1<<q for q in p) for p in combinations(L,2) if all(sum(1<<q for q in p)&f for f in root if f&side==f)}
            masks=[m for m in range(1<<len(L)) if not any(all(m>>j&1 for j,v in enumerate(L) if b>>v&1) for b in pairs)];options=set(masks)
            for m in masks:
                if any((m^(1<<j)) in options for j in range(len(L)) if not m>>j&1):continue
                allowed=sum(1<<q for j,q in enumerate(L) if m>>j&1)
                put([t for t in items if (t&side).bit_count()<=1 and not t&side&~allowed],limit)
    source=(OLD/'fullstars56.py').read_text().replace('range(12)',f'range({n})').replace('range(1,18) for f in physical(d)','range(1,16) for f in physical(d)')
    source=once(source,'root=tuple(F)+tuple(t<<6 for t in (F if d==20 else F[1:]))',f'root={F!r}')
    source=once(source,'for side in (63,63<<6):\n        put([t for t in Y if (t&side).bit_count()<=1],alpha)','valid_singletons(root,Y,alpha,put)')
    source=source.replace('63<<(6*j) for j in zero_sides',f'(63 if j==0 else {two}) for j in zero_sides').replace('4096|r',f'{1<<n}|r').replace('assert len(labels)==5','assert 2<=len(labels)<=6').replace('for j in range(5) if i>>j&1) for i in range(32)','for j in range(len(labels)) if i>>j&1) for i in range(1<<len(labels))')
    source=source.replace('put(Y,N-d);put(Y,N-d,-1)','put(Y,N-d);put(Y,N-d,-1);put([0],0)').replace('(17,6,2)[k-1]-occ','(15,6,2)[k-1]-occ').replace('(16 if secondnine=="unique" else 17)','15')
    source=once(source,'        for pat in source:\n            T=',f'        for pat in source:\n            if a in {small!r} and len(pat)+len(own)>14:continue\n            T=')
    if '--tight' in sys.argv:
        assert idx in range(11)
        source=source.replace('range(1,16) for f in physical(d)','range(1,15) for f in physical(d)').replace('if di>15:','if di>14:').replace('(15,6,2)[k-1]-occ','(14,6,2)[k-1]-occ')
    if '--min9' in sys.argv:
        assert N==56 and '--tight' in sys.argv
        source=once(source,'and len(pat)+len(own)>14:continue','and not 9<=len(pat)+len(own)<=14:continue')
    if '--all10' in sys.argv:
        assert N==56 and idx==9 and '--min9' in sys.argv and '--ext10' in sys.argv
        source=once(source,'and not 9<=len(pat)+len(own)<=14:continue','and not 10<=len(pat)+len(own)<=14:continue')
        source=once(source,'if di>14:allowed=False;break','if not 10<=di<=14:allowed=False;break')
    if '--min8at55' in sys.argv:
        assert N==55 and '--tight' in sys.argv
        source=once(source,'and len(pat)+len(own)>14:continue','and not 8<=len(pat)+len(own)<=14:continue')
    if '--nine' in sys.argv:
        assert idx in range(11)
        source=source.replace('range(9 if secondnine else 11)','range(9)').replace('source=projections(shape,binary,mode)','source=projections(shape,binary,1)').replace('min((10,3,1)[k-1]','min((8,3,1)[k-1]')
    if '--cells' in sys.argv:
        source=once(source,'            if allowed:out.append(ext)','            if allowed and all(2*v[0]+sum(v[1<<i] for i in range(4) if i!=j)<=63 for j in range(4)):out.append(ext)')
    if '--c62' in sys.argv:
        assert '--cells' in sys.argv
        source=once(source,'<=63 for j in range(4)','<=62 for j in range(4)')
    if '--ten-eight' in sys.argv:
        assert '--cells' in sys.argv and '--nine' in sys.argv
        source=once(source,'if allowed and all(2*v[0]', 'if allowed and (known[8]<10 or max(s1,s2,s3)<=7) and all(2*v[0]')
    if '--c61' in sys.argv:
        assert '--c62' in sys.argv
        source=once(source,'<=62 for j in range(4)','<=61 for j in range(4)')
    if '--c60' in sys.argv:
        assert '--c61' in sys.argv
        source=once(source,'<=61 for j in range(4)','<=60 for j in range(4)')
    if '--pair8' in sys.argv:
        assert '--ten-eight' in sys.argv
        source=once(source,'(known[8]<10 or max(s1,s2,s3)<=7)','(sum(x>=8 for x in (known[8],s1,s2,s3))<=1)')
    if '--sum40' in sys.argv:
        assert '--c60' in sys.argv and '--pair8' in sys.argv
        source=once(source,'if allowed and (sum(x>=8','if allowed and all(v[0]+sum(v[1<<i] for i in range(4) if j!=i)<=40 for j in range(4) if j==3 or known[8]<=8) and (sum(x>=8')
    if '--pure8' in sys.argv or '--global8' in sys.argv:
        assert idx==7 and '--nine' in sys.argv and '--local' in sys.argv
        source=source.replace('in product(range(9),repeat=3)','in product(range(8),repeat=3)').replace('min((8,3,1)[k-1]','min((7,3,1)[k-1]')
    if '--global9' in sys.argv:
        assert '--nine' in sys.argv
        source=once(source,'source=projections(shape,binary,1)','source=projections(shape,binary,2)')
    if '--reciprocal' in sys.argv:
        assert N==56 and idx in (1,9,10) and '--pair8' in sys.argv
        source=once(source,"T=[relabs[k] for k in pat];v=Counter", "T=[relabs[k] for k in pat]\n            if not shared_rows(root,a,T):continue\n            v=Counter")
    a=types.ModuleType('entire17_first');a.__file__=str(OLD/'fullstars56.py');exec(compile(source,str(OLD/'fullstars56.py'),'exec'),a.__dict__);a.valid_singletons=consistent
    if '--reciprocal' in sys.argv:
        from star_row_match import matcher
        a.shared_rows=matcher(a.rowtables,N)
    if check:
        cat=''.join(l+'\n' for l in replay_no20.independent_input().splitlines() if int(l.split()[0])<=15);a.input_data=lambda:cat
    if '--stream' in sys.argv:
        from streamed import projector
        if not check:
            cat=''.join(l+'\n' for l in (TOP/'complete_through15.txt').read_text().splitlines() if int(l.split()[0])<=(14 if '--tight' in sys.argv else 15))
            a.input_data=lambda:cat
        a.projections=projector(a.input_data,check)
    s=(OLD/'flag56.py').read_text().replace('range(12)',f'range({n})').replace('[0]*12',f'[0]*{n}').replace('63<<(6*j) for j in zero',f'(63 if j==0 else {two}) for j in zero')
    s=once(s,'root=tuple(F)+tuple(r<<6 for r in (F if d==20 else F[1:]))',f'root={F!r}')
    s=s.replace("secondnine='unique'","secondnine=False").replace('for j in range(5) if i>>j&1) for i in range(32)','for j in range(len(labs)) if i>>j&1) for i in range(1<<len(labs))')
    s=s.replace('min((16,6,2,1)','min((15,6,2,1)').replace('min(capacity,(8,3,1)','min(capacity,(10,3,1)')
    s=s.replace('            if N==56 and ((r&63==r and c&4032==c) or (r&4032==r and c&63==c)) and r.bit_count()==c.bit_count()==4:continue','')
    s=s.replace('used>=13','used>=12').replace('7 if ext8 and h==1 and not s else 8','7 if ext8 and h==1 and not s else 10').replace('14 if ext8 and h==1 and not s else 16','14 if ext8 and h==1 and not s else 15')
    s=s.replace('for co in facets(ext8):','for co in (facets(ext8) if ext8 else []):')
    s=once(s,'        for p in projections(shape,fbin,2):\n            scores=',f'        for p in projections(shape,fbin,0):\n            if a in {small!r} and len(p)//4+len(pstar)>14:continue\n            scores=')
    s=once(s,'    pb=add_blocks(', '    local_star=outer_corners(blocks,relevant,units,ix,profiles,input_data)\n    induced(root,Y,baseof,toref,canon,fw,sc,units,ix,G,cut,im)\n    pb=add_blocks(')
    s=once(s,'star_projection_blocks=sizes,','exterior_corner_blocks=local_star,star_projection_blocks=sizes,')
    if '--ext10' in sys.argv:
        assert N==56 and '--exact18' in sys.argv and '--outer' in sys.argv
    if '--hall' in sys.argv:
        s=once(s,'    pb=add_blocks(', '    hall_size=hall_cuts(N,root,Y,G,im,units,ix,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','hall_orbits=hall_size,exterior_corner_blocks=local_star,')
    if '--covers' in sys.argv:
        assert N==56 and '--exact18' in sys.argv
        s=once(s,'    pb=add_blocks(', '    n,witness_stats=witness_covers(root,space,ix,units,cut,n)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','witness_covers=witness_stats,exterior_corner_blocks=local_star,')
    if '--tight' in sys.argv:
        s=s.replace('min((15,6,2,1)','min((14,6,2,1)').replace('(14 if ext8 and h==1 and not s else 15)','14')
    if '--nine' in sys.argv:
        s=s.replace('min(capacity,(10,3,1)','min(capacity,(8,3,1)').replace('7 if ext8 and h==1 and not s else 10','7 if ext8 and h==1 and not s else 8').replace('for p in projections(shape,fbin,0):','for p in projections(shape,fbin,1):')
    if '--nine' in sys.argv:
        # The root-avoiding singleton slice is at most eight. Known p-rows count
        # against the general ceiling ten and are outside that root-avoiding slice.
        s=once(s,'            row[orig]-=upper*c0;cut(row,0)\n        for (s,h),row in through.items():','            if m==1 and h==0:upper=min(8,10-used)\n            row[orig]-=upper*c0;cut(row,0)\n        for (s,h),row in through.items():')
    if '--global9' in sys.argv:
        assert '--nine' in sys.argv
        s=once(s,'if m==1 and h==0:upper=min(8,10-used)','if m==1 and h==0:upper=8-used')
        s=once(s,'for p in projections(shape,fbin,1):','for p in projections(shape,fbin,2):')
    if '--cells' in sys.argv:
        s=once(s,'        for (s,h),row in sliceCount.items():','        exterior_three_cells(r,root,sliceCount,orig,c0,cut)\n        for (s,h),row in sliceCount.items():')
    if '--sum40' in sys.argv:
        s=once(s,'        exterior_three_cells(r,root,sliceCount,orig,c0,cut)','        secondary_sum40(r,root,sliceCount,orig,c0,cut)\n        exterior_three_cells(r,root,sliceCount,orig,c0,cut)')
    if '--pair8' in sys.argv:
        s=once(s,'        exterior_three_cells(r,root,sliceCount,orig,c0,cut)','        exterior_three_cells(r,root,sliceCount,orig,c0,cut)\n        exterior_eight_pairs(r,root,sliceCount,orig,c0,cut)')
    if '--pure8' in sys.argv or '--global8' in sys.argv:
        s=s.replace('if m==1 and h==0:upper=min(8,10-used)','if m==1 and h==0:upper=min(7,10-used)').replace('min(capacity,(8,3,1)','min(capacity,(7,3,1)')
    if '--global8' in sys.argv:
        s=once(s,'if m==1 and h==0:upper=min(7,10-used)','if m==1 and h==0:upper=7-used')
    if '--min9' in sys.argv:
        s=once(s,'and len(p)//4+len(pstar)>14:continue','and not 9<=len(p)//4+len(pstar)<=14:continue')
    if '--all10' in sys.argv:
        s=once(s,'and not 9<=len(p)//4+len(pstar)<=14:continue','and not 10<=len(p)//4+len(pstar)<=14:continue')
    if '--min8at55' in sys.argv:
        s=once(s,'and len(p)//4+len(pstar)>14:continue','and not 8<=len(p)//4+len(pstar)<=14:continue')
    if '--reciprocal' in sys.argv:
        s=once(s,'            scores=Counter()', '            if not shared_rows(root,a,[rel[p[j]] for j in range(0,len(p),4)]):continue\n            scores=Counter()')
    if '--board' in sys.argv:
        B=(18 if N==56 or '--board18' in sys.argv else 19)-1-n
        s=once(s,'        cap[t]=capacity',f'        cap[t]=min(capacity,comb({B},4-k))')
        s=once(s,'    pb=add_blocks(', '    explicit_board=literal_board(Y,relevant,cap,ix,units,baseof,toref,canon,fw,sc,im,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','explicit_board=explicit_board,exterior_corner_blocks=local_star,')
    if '--integral' in sys.argv:
        s=once(s,'    pb=add_blocks(', '    integral_trace=integral_traces(Y,relevant,cap,ix,units,baseof,toref,canon,profiles,im,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','integral_trace_cuts=integral_trace,exterior_corner_blocks=local_star,')
    if '--secondconnect' in sys.argv or '--secondary55' in sys.argv:
        assert N==56 and '--connected' in sys.argv or N==55 and '--min8at55' in sys.argv
        s=once(s,'    pb=add_blocks(', '    sec_connect=secondary_connected(root,Y,baseof,toref,canon,fw,sc,G,im,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','secondary_connected_cuts=sec_connect,exterior_corner_blocks=local_star,')
    if '--allcaps' in sys.argv:
        assert '--board' in sys.argv
        s=once(s,'    pb=add_blocks(', '    all_degrees=conditional_bounds(root,Y,relevant,units,ix,profiles,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','conditional_codegrees=all_degrees,exterior_corner_blocks=local_star,')
    if '--anchorcliques' in sys.argv:
        assert '--board' in sys.argv
        s=once(s,'    pb=add_blocks(', '    anchors_literal=literal_cliques(root,Y,relevant,ix,units,canon,fw,sc,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','literal_anchor_cliques=anchors_literal,exterior_corner_blocks=local_star,')
    if '--color' in sys.argv:
        assert '--global9' in sys.argv or '--global8' in sys.argv
        s=once(s,'    pb=add_blocks(', '    palette_size=colored_corners(N,root,Y,ix,G,units,blocks,physical_root)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','colored_point_blocks=palette_size,exterior_corner_blocks=local_star,')
    if '--named' in sys.argv:
        s=once(s,'    while point_todo:', '    anchors_by_site={}\n    while point_todo:')
        s=once(s,'        for p in projections(shape,fbin,', '        qdomain=defaultdict(set);anchors_by_site[a]=(kn,key,qdomain)\n        for p in projections(shape,fbin,')
        s=once(s,'                s=key[rel[p[off]]];scores[s,0]+=1', '                s=key[rel[p[off]]];qdomain[s].add(tuple(p[off+1:off+4]));scores[s,0]+=1')
        s=once(s,'    pb=add_blocks(', '    names=named_corners(blocks,relevant,units,ix,profiles,stabs,sites,anchors_by_site,im)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','named_anchor_blocks=names,exterior_corner_blocks=local_star,')
    if '--augment' in sys.argv:
        s=once(s,'    pb=add_blocks(', '    augmentation=augment(N,root,Y,cap,baseof,toref,canon,fw,sc,G,im,cut)\n    pb=add_blocks(')
        s=once(s,'exterior_corner_blocks=local_star,','expansion_witnesses=augmentation,exterior_corner_blocks=local_star,')
    if '--outer' in sys.argv:
        assert '--tight' in sys.argv and ext
        s=once(s,'for co in (facets(ext8) if ext8 else []):','for co,mass in outer_facets(input_data(),N):')
        s=once(s,'        cut(z,0)\n    # The three absolute','        cut(z,mass*((26 if N==55 else 23)-1-'+str(n)+'))\n    # The three absolute')
    if '--support20' in sys.argv:
        assert '--outer' in sys.argv
        s=once(s,'(26 if N==55 else 23)','(20 if N==55 else 19)')
    if '--support19' in sys.argv:
        assert N==55 and '--support20' in sys.argv
        s=once(s,'(20 if N==55 else 19)','19')
    if '--board18' in sys.argv:
        assert N==55 and '--board' in sys.argv and '--support19' in sys.argv
        s=once(s,'mass*(19-1-','mass*(18-1-')
    if '--exact18' in sys.argv:
        assert '--outer' in sys.argv and '--support20' in sys.argv and N==56
        s=once(s,'(20 if N==55 else 19)','18')
    if '--compact' in sys.argv:
        s=once(s,'        pats=set();rel=', '        pats=SparseCollector();rel=')
        s=once(s,'            pats.add(tuple(sorted(scores.items())))','            pats.add(scores)')
        s=once(s,'sorted(set(by)|{k for pat in pats for k,w in pat})','sorted(set(by)|set(pats.ids))')
        s=once(s,'sorted(tuple((idx[k],w) for k,w in pat) for pat in pats)','pats.finalize(idx)')
    b=types.ModuleType('entire17_second');b.__file__=str(OLD/'flag56.py');exec(compile(s,str(OLD/'flag56.py'),'exec'),b.__dict__)
    if '--reciprocal' in sys.argv:b.shared_rows=a.shared_rows
    if '--board' in sys.argv:
        from finite_board import add as board_add
        b.literal_board=lambda *args:board_add(B,*args,triangles='--triplecuts' in sys.argv,sparse='--sparseboard' in sys.argv)
    if '--integral' in sys.argv:
        from integral_traces import add as integral_traces
        b.integral_traces=integral_traces
    if '--secondconnect' in sys.argv or '--secondary55' in sys.argv:
        from secondary_connectivity import add as secondary_connected
        b.secondary_connected=lambda *args:secondary_connected(*args,robust='--doubleconnect' in sys.argv)
    if '--allcaps' in sys.argv:
        from conditional_degrees import add as degree_add
        b.conditional_bounds=lambda *args:degree_add(N,B,*args,c60='--c60' in sys.argv,external10='--ext10' in sys.argv,minimum8='--min8at55' in sys.argv,all10='--all10' in sys.argv)
    if '--anchorcliques' in sys.argv:
        from anchor_cliques import add as clique_add
        b.literal_cliques=lambda *args:clique_add(B,*args)
    if '--color' in sys.argv:
        from colored import add_to_flags
        b.colored_corners=add_to_flags;b.physical_root=idx
    if '--named' in sys.argv:
        from named_corners import add as named_corners
        b.named_corners=named_corners
    if '--augment' in sys.argv:
        from augment import add as augmentation
        b.augment=lambda *args:augmentation(*args,removals='--removals' in sys.argv,swap='--swap' in sys.argv,flips='--flips' in sys.argv,fresh='--fresh' in sys.argv,closed='--closed' in sys.argv,latest='--latest' in sys.argv)
    if '--outer' in sys.argv:
        from outer_hull import facets as outer_facets
        b.outer_facets=lambda data,order:outer_facets(data,order,min_ext=10 if '--ext10' in sys.argv else 8 if '--min8at55' in sys.argv else 0,positive='--exact18' in sys.argv,limit=60 if '--c60' in sys.argv else 61 if '--c61' in sys.argv else 62)
    if '--compact' in sys.argv:
        from streamed import SparseCollector
        b.SparseCollector=SparseCollector
    if '--sum40' in sys.argv:
        from three_cells import exterior
        b.secondary_sum40=lambda *args:exterior(*args,limit=40,disjoint_weight=1)
    if '--pair8' in sys.argv:
        from three_cells import pair8 as exterior_eight_pairs
        b.exterior_eight_pairs=exterior_eight_pairs
    if '--cells' in sys.argv:
        from three_cells import exterior
        b.exterior_three_cells=lambda *args:exterior(*args,limit=60 if '--c60' in sys.argv else 61 if '--c61' in sys.argv else 62 if '--c62' in sys.argv else 63)
    for k in ('input_data','initial','projections','rowtables'):setattr(b,k,getattr(a,k))
    if '--hall' in sys.argv:
        import hall_rows
        b.hall_cuts=lambda *args:hall_rows.cuts(*args,connected='--connected' in sys.argv,robust='--doubleconnect' in sys.argv,small='--smallconnect' in sys.argv,short_hall='--sparsehall' in sys.argv)
    if '--covers' in sys.argv:
        from witness_cover import add as witness_covers
        b.witness_covers=witness_covers
    b.build_marks=gen.marks;b.join_blocks=gen.sides;b.induced=turan_flags.add
    if ext and '--local' in sys.argv:
        code=(TOP/'external_corner.py').read_text().replace('if d>14 or','if not admissible(f,-1,N) or d>14 or')
        m=types.ModuleType('exterior_geometric');m.__file__=str(TOP/'external_corner.py')
        from local_geometry import admissible
        m.N=N;m.admissible=lambda f,p,order:('--ext10' not in sys.argv or len(f)>=10) and ('--min8at55' not in sys.argv or len(f)>=8) and admissible(f,p,order,60 if '--c60' in sys.argv else 61 if '--c61' in sys.argv else 62);exec(compile(code,m.__file__,'exec'),m.__dict__);b.outer_corners=m.add
    elif ext:b.outer_corners=external_corner.add
    else:
        code=(TOP/'external_corner.py').read_text().replace('if d>14 or (d>=8 and has_eight(tuple(f))):','if d>15:')
        m=types.ModuleType('external17_without_eight_ban');m.__file__=str(TOP/'external_corner.py');exec(compile(code,m.__file__,'exec'),m.__dict__);b.outer_corners=m.add
    return b
def run(idx,zero,N,ext,check):
    if '--local' in sys.argv:assert idx in range(11) and '--tight' in sys.argv
    small=(7,8,10,11) if idx==7 else ()
    if '--tight' in sys.argv:
        assert idx in range(11)
        small=tuple(range(max(map(int,(H.parent/f'first_{idx}.txt').read_text().split())).bit_length()))
    b=load(idx,check,ext,small,N)
    suffix='_global8' if '--global8' in sys.argv else '_pure8' if '--pure8' in sys.argv else ''
    suffix+=('_h60' if '--c60' in sys.argv else '_h61' if '--c61' in sys.argv else '')
    bins=[f'/tmp/sf17_local_{role}_{N}{suffix}' if '--local' in sys.argv else f'/tmp/sf18_general_{role}' for role in ('ordinary','flags')]
    model,meta=b.build(17,N,*bins,j=int('--rowjoins' in sys.argv),zero=() if zero<0 else (0,1) if zero==2 else (zero,),sideblocks='--nosides' not in sys.argv,ext8=ext,freeMixed=True)
    path=H/(f'price_{idx}_{zero}_{N}_{int(ext)}'+('_hall' if '--hall' in sys.argv else '')+('_hshort' if '--sparsehall' in sys.argv else '')+('_connect' if '--connected' in sys.argv else '')+('_cover' if '--covers' in sys.argv else '')+('_double' if '--doubleconnect' in sys.argv else '')+('_short' if '--smallconnect' in sys.argv else '')+('_sc' if '--secondconnect' in sys.argv else '')+('_sc55' if '--secondary55' in sys.argv else '')+('_tight' if '--tight' in sys.argv else '')+('_min9' if '--min9' in sys.argv else '')+('_m8' if '--min8at55' in sys.argv else '')+('_ext10' if '--ext10' in sys.argv else '')+('_all10' if '--all10' in sys.argv else '')+('_recip' if '--reciprocal' in sys.argv else '')+('_joins' if '--rowjoins' in sys.argv else '')+('_nosides' if '--nosides' in sys.argv else '')+('_nine' if '--nine' in sys.argv else '')+('_cells' if '--cells' in sys.argv else '')+('_c62' if '--c62' in sys.argv else '')+('_h60' if '--c60' in sys.argv else '_h61' if '--c61' in sys.argv else '')+('_pair8' if '--pair8' in sys.argv else '')+('_s40' if '--sum40' in sys.argv else '')+('_local' if '--local' in sys.argv else '')+('_outer' if '--outer' in sys.argv else '')+('_support20' if '--support20' in sys.argv else '')+('_s19' if '--support19' in sys.argv else '')+('_b18' if '--board18' in sys.argv else '')+('_exact18' if '--exact18' in sys.argv else '')+('_ten8' if '--ten-eight' in sys.argv else '')+('_augment' if '--augment' in sys.argv else '')+('_removals' if '--removals' in sys.argv else '')+('_swap' if '--swap' in sys.argv else '')+('_flips' if '--flips' in sys.argv else '')+('_fresh' if '--fresh' in sys.argv else '') +('_closed' if '--closed' in sys.argv else '')+('_latest' if '--latest' in sys.argv else '')+('_named' if '--named' in sys.argv else '')+('_board' if '--board' in sys.argv else '')+('_sparse' if '--sparseboard' in sys.argv else '')+('_tri' if '--triplecuts' in sys.argv else '')+('_ac' if '--anchorcliques' in sys.argv else '')+('_allcap' if '--allcaps' in sys.argv else '')+('_int' if '--integral' in sys.argv else '')+('_color' if '--color' in sys.argv else '')+('_palette' if '--palette' in sys.argv else '')+('_global9' if '--global9' in sys.argv else '')+('_global8' if '--global8' in sys.argv else '_pure8' if '--pure8' in sys.argv else '')+'.json');print('seventeen',idx,zero,N,meta,flush=True)
    if '--primal' in sys.argv:path=path.with_name(path.stem+'_primal.json')
    if '--packmodel' in sys.argv:
        from packed_model import pack
        model=pack(model)
    if check:v=json.loads(path.read_text())['cert']
    elif '--primal' in sys.argv:
        from primal_search import discover
        v=discover(model,path.with_suffix('.primal_seed.json'),b.exact)
    elif '--packed' in sys.argv:
        from packed_discovery import discover
        v=discover(model,path.with_suffix('.seed.json'),b.exact)
    else:v=discovery.instrument(b.discover,path.with_suffix('.seed.json'))(model)
    cost=None if v is None else replay_no20.math_cost(model,v)
    if check:assert cost==b.exact(model,v)==json.loads(path.read_text())['margin']
    else:path.write_text(json.dumps(dict(cert=v,margin=cost,meta=meta),separators=(',',':'))+'\n')
    print('seventeen integer margin',idx,zero,N,int(ext),cost,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:4]),'--ext8' in sys.argv,'--check' in sys.argv)

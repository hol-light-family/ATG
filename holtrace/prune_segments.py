# prune_segments.py: PRUNING THE SEGMENTS of one traced session with HOLTrace's pruner
# holtrace-prune. The pruner takes one trace file and the names of the theorems to keep; it
# writes the lines that those theorems depend on, in the order of the file. A segment depends
# on earlier segments through its axiom lines, so the segments are pruned FROM THE LAST ONE
# BACKWARDS:
#   - the last segment is pruned to the headline theorems;
#   - every axiom line that a pruned segment still has, and that is not one of the three
#     axioms of HOL Light, states a theorem that an earlier segment names HTL_n; that name is
#     then WANTED in that segment (the earliest that names the statement);
#   - a segment is pruned to its wanted names when all later segments are pruned. A segment
#     of which no name is wanted becomes the empty trace (its first line alone).
# The pruned segments are HOLTrace files like the others and are checked like the others, by
# holtrace-verify, by the replay and by the link check: nothing is taken on trust from the
# pruner or from this script. If a needed line were dropped, a check would refuse.
#
#   python3 -I prune_segments.py --manifest M --headlines "NAME .." --pruner HOLTRACE-PRUNE
#                                --out DIR [--sum DIR] [--jobs N]
# M: the tracer's manifest of the run; DIR gets the pruned segments seg.NNNN.50, a manifest
# seg.manifest of the same form, and prune.tsv: a line per segment with the bytes and the
# theorem lines before and after, the names wanted, the cpu time and the peak memory of the
# pruner (the memory only where GNU time is at hand). --sum DIR: the summaries that the link
# check keeps of the unpruned segments (they are made if they are missing). Exit status 0: all
# segments pruned.
import hashlib, importlib.util, os, resource, subprocess, sys, time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('seglink', os.path.join(HERE, 'seglink.py'))
seglink = importlib.util.module_from_spec(spec)
sys.modules['seglink'] = seglink
spec.loader.exec_module(seglink)

def main(argv):
    opt = dict(jobs='4')
    i = 0
    while i < len(argv):
        if argv[i] in ('--manifest', '--headlines', '--pruner', '--out', '--sum', '--jobs'):
            opt[argv[i][2:]] = argv[i + 1]; i += 2
        else:
            sys.exit('usage: prune_segments.py --manifest M --headlines "NAME .." '
                     '--pruner HOLTRACE-PRUNE --out DIR [--sum DIR] [--jobs N]')
    segs = [l.split()[2] for l in open(opt['manifest']) if l.startswith('SEG ')]
    heads = opt['headlines'].split()
    out = opt['out']
    os.makedirs(out, exist_ok=True)
    # the unpruned segments: their names and axiom lines (the summaries of the link check)
    args = [(p, os.path.join(opt['sum'], '%04d.sum' % k) if 'sum' in opt else None)
            for k, p in enumerate(segs, 1)]
    if int(opt['jobs']) > 1:
        import multiprocessing
        multiprocessing.set_start_method('fork')
        with multiprocessing.Pool(int(opt['jobs'])) as pool:
            sums = pool.map(seglink.scan_cached, args, 1)
    else:
        sums = [seglink.scan_cached(a) for a in args]
    for s in sums:
        if isinstance(s, str):
            sys.exit('PRUNE-FAILED ' + s)
    axioms = seglink.hol_axioms()
    named = {}       # statement without hypotheses -> (segment, name), the earliest
    for k, s in enumerate(sums, 1):
        for (ln, name, thid, nh, ctid, d) in s['names']:
            if nh == 0:
                named.setdefault(d, (k, name))
    wanted = dict((k, set()) for k in range(1, len(segs) + 1))
    wanted[len(segs)] = set(h.encode() for h in heads)
    rows = {}
    for k in range(len(segs), 0, -1):
        src, dst = segs[k - 1], os.path.join(out, 'seg.%04d.50' % k)
        have = set(x[1] for x in sums[k - 1]['names'])
        missing = wanted[k] - have
        if missing:
            sys.exit('PRUNE-FAILED segment %d does not name %s' % (
                k, b' '.join(sorted(missing)[:5]).decode()))
        t0 = time.time()
        if wanted[k]:
            # under GNU time where it is at hand: the peak memory that wait4 reports for a
            # child of this process would include the memory of this process itself
            cmd = [opt['pruner']] + sorted(n.decode() for n in wanted[k])
            if GTIME:
                cmd = ['/usr/bin/time', '-f', '%U %S %M', '-o', dst + '.time'] + cmd
            with open(src, 'rb') as fi, open(dst + '.tmp', 'wb') as fo:
                p = subprocess.Popen(cmd, stdin=fi, stdout=fo)
                _, status, ru = os.wait4(p.pid, 0)
            if status != 0:
                sys.exit('PRUNE-FAILED the pruner ended with status %d on segment %d'
                         % (status, k))
            cpu, rss = ru.ru_utime + ru.ru_stime, 0
            if GTIME:
                w = open(dst + '.time').read().split()
                cpu, rss = float(w[-3]) + float(w[-2]), int(w[-1])
                os.remove(dst + '.time')
        else:
            open(dst + '.tmp', 'wb').write(b'HOLTrace 1\n')
            cpu, rss = 0.0, 0
        os.replace(dst + '.tmp', dst)
        try:
            s = seglink.scan(dst)
        except seglink.Refused as e:
            sys.exit('PRUNE-FAILED %s' % e)
        nax = nlink = 0
        for (ln, tid, d) in s['x']:
            if d in axioms:
                nax += 1
            elif d in named and named[d][0] < k:
                nlink += 1
                wanted[named[d][0]].add(named[d][1])
            else:
                sys.exit('PRUNE-FAILED segment %d line %d: no earlier segment names the '
                         'statement of this axiom line' % (k, ln))
        rows[k] = dict(file=dst, bytes0=os.path.getsize(src), bytes=os.path.getsize(dst),
                       thms0=sums[k - 1]['thms'], thms=s['thms'], types=s['types'],
                       terms=s['terms'], names0=len(sums[k - 1]['names']), names=len(s['names']),
                       wanted=len(wanted[k]), nax=nax, nlink=nlink,
                       redecl=len(s['consts']) + len(s['tydefs']), cpu=cpu, rss=rss,
                       wall=time.time() - t0)
        print('PRUNED %d bytes %d -> %d theorems %d -> %d names wanted %d kept %d '
              'axiom lines %d + %d pruner_cpu=%.1fs pruner_maxrss=%dkB'
              % (k, rows[k]['bytes0'], rows[k]['bytes'], rows[k]['thms0'], rows[k]['thms'],
                 rows[k]['wanted'], rows[k]['names'], nax, nlink, cpu, rss), flush=True)
    with open(os.path.join(out, 'seg.manifest'), 'w') as m, \
         open(os.path.join(out, 'prune.tsv'), 'w') as t:
        t.write('segment\tbytes\tbytes_pruned\ttheorems\ttheorems_pruned\tnames\tnames_wanted\t'
                'names_kept\taxiom_lines_hol\taxiom_lines_linked\tpruner_cpu_s\t'
                'pruner_maxrss_kb\n')
        for k in range(1, len(segs) + 1):
            r = rows[k]
            m.write('SEG %d %s bytes=%d types=%d terms=%d thms=%d infs=%d alive=%d named=%d '
                    'hyp=0 imports=%d hypimports=0 redecl=%d%s\n'
                    % (k, r['file'], r['bytes'], r['types'], r['terms'], r['thms'], r['thms'],
                       r['names'], r['names'], r['nax'] + r['nlink'], r['redecl'],
                       ' last' if k == len(segs) else ''))
            t.write('%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%.1f\t%d\n'
                    % (k, r['bytes0'], r['bytes'], r['thms0'], r['thms'], r['names0'],
                       r['wanted'], r['names'], r['nax'], r['nlink'], r['cpu'], r['rss']))
    b0 = sum(r['bytes0'] for r in rows.values())
    b1 = sum(r['bytes'] for r in rows.values())
    ru = resource.getrusage(resource.RUSAGE_SELF)
    rc = resource.getrusage(resource.RUSAGE_CHILDREN)
    print('PRUNE-OK segments=%d bytes=%d pruned=%d (%.1f per cent) theorems=%d pruned=%d '
          'pruner_cpu_s=%.0f pruner_maxrss_kb=%d all_cpu_s=%.0f elapsed_s=%.0f'
          % (len(segs), b0, b1, 100.0 * b1 / b0, sum(r['thms0'] for r in rows.values()),
             sum(r['thms'] for r in rows.values()), sum(r['cpu'] for r in rows.values()),
             max(r['rss'] for r in rows.values()),
             ru.ru_utime + ru.ru_stime + rc.ru_utime + rc.ru_stime, time.time() - T0))
    return 0

T0 = time.time()
GTIME = subprocess.run(['/usr/bin/time', '-f', '%M', 'true'], capture_output=True).returncode == 0 \
    if os.path.exists('/usr/bin/time') else False
if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))

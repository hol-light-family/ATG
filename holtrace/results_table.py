# results_table.py: the tables of a run of run_holtrace.sh, as README.md shows them for our runs.
#   python3 -I results_table.py RUN_DIR
# RUN_DIR (WORK_DIR/run/NAME) holds seg.manifest (the tracer's line per closed segment),
# ccheck.txt (the C checker's line per segment), trace.log, replay.log and link.log, and the
# three files of the headline theorems (statements.traced.tsv, statements.replay.tsv,
# statements.link.tsv). Output, in Markdown: a table of the steps (cpu time, peak memory); a
# table of the segments with the numbers of the C checker's lines; a table of the links between
# them (alive: theorems alive at the cut; named: those that got a name HTL_n; linked: axiom
# lines answered by a theorem of an earlier segment; axioms: axiom lines matched with an axiom
# of the session; constants and types matched with the session's or new in it; cpu time of the
# restore); a table of the headline theorems (the first twelve digits of the digest of the
# statement and of the digest of the statement with its definitions, the numbers of the
# constants and types under it), with a line that says whether the traced session, the replay
# and the link check wrote the same lines; and the last lines of the replay.
import os, re, sys, textwrap

def num(n):
    return '{:,}'.format(n)

def fields(s):
    """the fields name=value of a log line"""
    return dict(x.split('=', 1) for x in s.split() if '=' in x)

def hms(sec):
    sec = int(round(sec))
    if sec < 600:
        return '%d s' % sec
    return '%d h %02d min' % (sec // 3600, sec % 3600 // 60) if sec >= 3600 else '%d min' % (
        sec // 60)

def gib(kb):
    return '%.1f GiB' % (kb / 1048576.0)

MANIFEST = ('bytes', 'types', 'terms', 'thms', 'infs', 'alive', 'named', 'hyp', 'imports',
            'hypimports', 'redecl')

def read_manifest(path):
    """one entry per closed segment, from the tracer's lines SEG k file name=value .."""
    segs = []
    for l in (open(path) if os.path.exists(path) else []):
        w = l.split()
        if len(w) > 3 and w[0] == 'SEG' and 'redecl=' in l:
            f = fields(l)
            s = dict((a, int(f[a])) for a in MANIFEST)
            s.update(k=int(w[1]), file=w[2], inside='inside' in w, last=(w[-1] == 'last'))
            segs.append(s)
    return segs

CHECK = re.compile(r'^CHECK (\d+) (\S+) verified (\d+) bytes, (\d+) lines, (\d+) types, '
                   r'(\d+) terms, (\d+) infs, (\d+) thms, (\d+) typedefs(.*)$')
CHECKED = ('bytes', 'lines', 'types', 'terms', 'infs', 'thms', 'typedefs')

def seconds(s):
    """12.5s or 10.1s+0.4s -> seconds"""
    try:
        return sum(float(x.rstrip('s')) for x in s.split('+'))
    except (AttributeError, ValueError):
        return None

def read_ccheck(path):
    """segment -> the numbers of the line of holtrace-verify, where it says verified"""
    out = {}
    for l in (open(path) if os.path.exists(path) else []):
        m = CHECK.match(l)
        if m:
            c = dict((a, int(m.group(i + 3))) for i, a in enumerate(CHECKED))
            f = fields(m.group(10))
            c.update(time=seconds(f.get('time')), cpu=seconds(f.get('cpu')),
                     maxrss=int(f['maxrss'].rstrip('kB')) if 'maxrss' in f else None)
            out[int(m.group(1))] = c
    return out

STAT = re.compile(r'^(axioms|typedefs|constants): (\d+) = matching (\d+) \+ creating (\d+)')
MARKS = ('CORE-STATEMENT', 'HEADLINES', 'HEADLINE-MISSING', 'HEADLINE-DIFFERENT', 'NAMES-CHECK',
         'NAME-MISSING', 'NAME-DIFFERENT', 'AXIOM', 'REPLAY-DONE', 'REPLAY-REFUSED',
         'LINK-FAILED', 'FOLLOW-GAVE-UP')

def read_replay(path):
    """segment -> the counts of its restore; the marked lines of the log (without @@); the
       restored headline theorems as the session printed them"""
    segs, cur, marks, thms, more = {}, {}, [], {}, None
    for l in (open(path, errors='replace') if os.path.exists(path) else []):
        l = l.rstrip('\n')
        if more is not None:                  # a marked line that goes on over several lines
            more += '\n' + l
            if l.endswith('@@'):
                marks.append(more[:-2]); more = None
            continue
        m = STAT.match(l)
        if m:
            cur[m.group(1)] = (int(m.group(3)), int(m.group(4)))
            continue
        i = l.find('@@')
        if i < 0:
            continue
        body = l[i + 2:]
        word = body.split(' ')[0].rstrip('@')
        if word == 'RESTORED':
            f = fields(body[:-2])
            r = dict(cur, htl=int(f['names_HTL']), linked=int(f['axiom_lines_answered']),
                     cpu=float(f['cpu']), rss=int(f['rss_kb']))
            segs[int(f['seg'])] = r
            cur = {}
        elif word == 'THM' and body.endswith('@@'):
            w = body[:-2].split(' ', 2)
            thms[w[1]] = w[2] if len(w) > 2 else ''
        elif word in MARKS:
            if body.endswith('@@'):
                marks.append(body[:-2])
            else:
                more = body
    return segs, marks, thms

def grep_fields(path, mark):
    """the fields of the last line of a log that has the mark"""
    out = {}
    for l in (open(path, errors='replace') if os.path.exists(path) else []):
        i = l.find(mark)
        if i >= 0:
            out = fields(l[i:].rstrip('\n').rstrip('@'))
    return out

def read_statements(path):
    if not os.path.exists(path):
        return None
    return [l.rstrip('\n').split('\t') for l in open(path)]

def row(cells):
    return '| ' + ' | '.join(str(c) for c in cells) + ' |'

def tables(run):
    """the tables of the run directory, and what they were made from"""
    segs = read_manifest(os.path.join(run, 'seg.manifest'))
    cc = read_ccheck(os.path.join(run, 'ccheck.txt'))
    rp, marks, thms = read_replay(os.path.join(run, 'replay.log'))
    t1 = [row(['segment', 'bytes', 'lines', 'types', 'terms', 'inferences', 'type definitions',
               'C checker']), row(['---'] * 8)]
    t2 = [row(['segment', 'alive', 'named', 'linked', 'axioms', 'constants matched', 'new',
               'types matched', 'new', 'cpu']), row(['---'] * 10)]
    tot1, tot2, nver, nrest = [0] * 6, [0] * 8, 0, 0
    for s in segs:
        k, c, r = s['k'], cc.get(s['k']), rp.get(s['k'])
        ok = c is not None and c['bytes'] == s['bytes']
        nver += ok
        v = [s['bytes'], c['lines'] if ok else None, s['types'], s['terms'],
             c['infs'] if ok else s['thms'], c['typedefs'] if ok else None]
        tot1 = [a + (b or 0) for a, b in zip(tot1, v)]
        t1.append(row([k] + [num(x) if x is not None else '' for x in v]
                      + ['verified' if ok else '']))
        w = [s['alive'], s['named']] + [0] * 6
        if r is not None and len(r) >= 7:
            nrest += 1
            w[2:] = [r['linked'], r['axioms'][0], r['constants'][0], r['constants'][1],
                     r['typedefs'][0], r['typedefs'][1]]
            t2.append(row([k] + [num(x) for x in w] + [num(round(r['cpu'])) + ' s']))
        else:
            t2.append(row([k, num(s['alive']), num(s['named'])] + [''] * 7))
        tot2 = [a + b for a, b in zip(tot2, w)]
    t1.append(row(['all'] + [num(x) for x in tot1] + ['%d of %d' % (nver, len(segs))]))
    cpu = sum(r['cpu'] for r in rp.values())
    t2.append(row(['all'] + [num(x) for x in tot2] + [num(round(cpu)) + ' s']))
    # the steps: cpu time and peak memory, from the logs of the processes themselves
    te = grep_fields(os.path.join(run, 'trace.log'), '@@TRACE-END ')
    rd = grep_fields(os.path.join(run, 'replay.log'), '@@REPLAY-DONE ')
    lt = grep_fields(os.path.join(run, 'link.log'), 'LINK-TIME ')
    t0 = [row(['step', 'cpu time', 'peak memory']), row(['---'] * 3)]
    if te:
        t0.append(row(['traced load (one session)', hms(float(te['cpu'])),
                       gib(int(te.get('hwm_kb', te['rss_kb'])))]))
    if rd:
        t0.append(row(['replay of the segments (one session)', hms(float(rd['cpu'])),
                       gib(int(rd.get('hwm_kb', rd['rss_kb'])))]))
    cs = [c for c in cc.values() if c['time'] is not None]
    if cs:
        cpus = [c['cpu'] if c['cpu'] is not None else c['time'] for c in cs]
        mem = [c['maxrss'] for c in cs if c['maxrss'] is not None]
        t0.append(row(['C checker, all %d segments (a segment: %.0f to %.0f s)'
                       % (len(cs), min(cpus), max(cpus)), hms(sum(cpus)),
                       (gib(max(mem)) + ' (largest segment)') if mem else '']))
    if lt:
        t0.append(row(['link check (all its processes)', hms(float(lt['cpu_s'])),
                       gib(int(lt['maxrss_kb'])) + ' (largest process)']))
    # the headline theorems
    st = [read_statements(os.path.join(run, 'statements.%s.tsv' % x))
          for x in ('traced', 'replay', 'link')]
    t3 = None
    if st[0]:
        t3 = [row(['theorem', 'sha256 of the statement', 'sha256 with the definitions',
                   'constants', 'types']), row(['---'] * 5)]
        for l in st[0]:
            t3.append(row(['`%s`' % l[0] + (' (%s hypotheses)' % l[1] if l[1] != '0' else ''),
                           '`%s..`' % l[2][:12], '`%s..`' % l[3][:12], l[4], l[5]]))
        same = ['the same lines' if s == st[0] else 'OTHER LINES' if s is not None else 'no file'
                for s in st[1:]]
        t3.append('')
        t3.append(textwrap.fill('The %d lines of the traced session; the replay has %s, the '
                                'link check has %s.' % (len(st[0]), same[0], same[1]), 100))
    info = dict(segs=segs, cc=cc, rp=rp, marks=marks, thms=thms, verified=nver, restored=nrest,
                complete=bool(segs) and segs[-1]['last'], statements=st)
    return '\n'.join(t0), '\n'.join(t1), '\n'.join(t2), t3 and '\n'.join(t3), info

if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('usage: python3 -I results_table.py RUN_DIR')
    t0, t1, t2, t3, info = tables(sys.argv[1])
    print(t0 + '\n\n' + t1 + '\n\n' + t2 + '\n')
    if t3:
        print(t3 + '\n')
    print('```')
    for m in info['marks']:
        print(textwrap.fill(m, 100, subsequent_indent='    ', break_long_words=False,
                            break_on_hyphens=False))
    print('```')
    if not info['complete']:
        print('\n(the trace is not complete: the manifest has no last segment)')

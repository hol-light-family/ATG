# hashtt_copy.py: the copy of the repository's files that the tracing session loads.
# HOLTrace's install+hashtt gives the constructors Tyapp, Var, Const, Comb, Abs and Sequent of
# the kernel one more field (a hash) and rewrites every pattern on them in the .ml files of HOL
# Light. A file of the proofs that matches on these constructors needs the same rewrite to load
# in the tracing copy. This script copies every file of the repository and applies the
# installer's rewrite to the .ml files (its functions processwords and process, taken as text
# from the file install-worker of the HOLTrace package: pure functions on text). The other
# files are copied as they are: a proof may read a data file. The repository itself is not
# changed.
#   python3 -I hashtt_copy.py INSTALL_WORKER REPOSITORY COPY LISTFILE [SKIP ..]
# The directories .git and holtrace of the repository are left out, and so are the entries
# SKIP of its root. LISTFILE gets one line per changed line: file:line, before, after.
import os, shutil, sys

iw, src, dst, listfile = sys.argv[1:5]
skip = set(['.git', 'holtrace'] + sys.argv[5:])
text = open(iw).read()
ns = {}
exec(text[text.index('def processwords(W):'):text.index('def process_fusion(x):')], ns)
process = ns['process']
nfiles = nml = nchanged = nlines = 0
out = open(listfile, 'w')
for (sub, dirs, files) in os.walk(src):
    if sub == src:
        dirs[:] = [d for d in dirs if d not in skip]
    dirs.sort()
    rel = os.path.relpath(sub, src)
    for fn in sorted(files):
        if sub == src and fn in skip:
            continue
        nfiles += 1
        os.makedirs(os.path.join(dst, rel), exist_ok=True)
        if not fn.endswith('.ml'):
            shutil.copyfile(os.path.join(sub, fn), os.path.join(dst, rel, fn))
            continue
        nml += 1
        x = open(os.path.join(sub, fn), encoding='latin-1', newline='').read()
        y = process(x)
        open(os.path.join(dst, rel, fn), 'w', encoding='latin-1', newline='').write(y)
        if y != x:
            nchanged += 1
            xl, yl = x.split('\n'), y.split('\n')
            for i in range(min(len(xl), len(yl))):
                if xl[i] != yl[i]:
                    nlines += 1
                    out.write('%s:%d\t%s\t=>\t%s\n'
                              % (os.path.normpath(os.path.join(rel, fn)), i + 1, xl[i], yl[i]))
out.close()
print('pattern rewrite: %d files copied, %d of them .ml, %d changed, %d lines'
      % (nfiles, nml, nchanged, nlines))

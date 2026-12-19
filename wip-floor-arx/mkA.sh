#!/bin/bash
S=/private/tmp/claude-501/-Users-ember-dev-dregg-winter-workshop/01a28b79-cf0b-7b92-95b7-b5c0cf7d5933/scratchpad
L=~/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin/lean
cd /Users/ember/dev/dregg-winter-workshop/dsig-v2/lean
LP=$(lake env printenv LEAN_PATH)
if [ "$REBUILD" = 1 ]; then (cd $S/ov && LEAN_PATH="$S/ov:$LP" $L -R $S/ov -o Dsig/Verifier/SlbcCheckC.olean -i Dsig/Verifier/SlbcCheckC.ilean -M 8000 Dsig/Verifier/SlbcCheckC.lean 2>&1 | head -10); fi
python3 - "$@" <<'PY'
import sys
S='/private/tmp/claude-501/-Users-ember-dev-dregg-winter-workshop/01a28b79-cf0b-7b92-95b7-b5c0cf7d5933/scratchpad/'
s=open('Dsig/Verifier/SlbcCheckCSound.lean').read()
body=''.join(open(S+'v4/'+f).read() for f in sys.argv[1:])
s=s.replace('import Dsig.Compiler.SlabCallKeccak','import Dsig.Compiler.SlabCallKeccak\nimport Dsig.Compiler.SlabCallArx\nimport Dsig.Compiler.ArxReloc',1)
i=s.index('/-! ## Calls: `Keccak-f[1600]` -/')
open(S+'v4/TA.lean','w').write(s[:i]+body+'\nend Dsig.Verifier.SlbcCheckCSound\n')
PY
LEAN_PATH="$S/ov:$LP" $L -M 8000 $S/v4/TA.lean > $S/v4/TA.log 2>&1; echo "lean rc=$? errors=$(grep -c ': error' $S/v4/TA.log)"; grep -A8 ': error' $S/v4/TA.log | cut -c1-220 | head -50

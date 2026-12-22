import sys
M = {'⇒':'\\<Rightarrow>','⟹':'\\<Longrightarrow>','⋀':'\\<And>','∀':'\\<forall>','∃':'\\<exists>','λ':'\\<lambda>',
'∧':'\\<and>','∨':'\\<or>','¬':'\\<not>','⟶':'\\<longrightarrow>','⟷':'\\<longleftrightarrow>','≤':'\\<le>','≠':'\\<noteq>',
'∈':'\\<in>','∉':'\\<notin>','⊆':'\\<subseteq>','×':'\\<times>','⤜':'\\<bind>','←':'\\<leftarrow>','↦':'\\<mapsto>',
'⇀':'\\<rightharpoonup>','∘':'\\<circ>','‹':'\\<open>','›':'\\<close>','𝒜':'\\<A>','𝒢':'\\<G>','ℐ':'\\<I>','ρ':'\\<rho>',
'σ':'\\<sigma>','≡':'\\<equiv>','⦇':'\\<lparr>','⦈':'\\<rparr>','¦':'\\<bar>','…':'\\<dots>','∫':'\\<integral>','∂':'\\<partial>',
'†':'\\<dagger>','√':'\\<surd>','⊢':'\\<turnstile>','∪':'\\<union>','∩':'\\<inter>','ℬ':'\\<B>','⟦':'\\<lbrakk>','⟧':'\\<rbrakk>','𝒮':'\\<S>','τ':'\\<tau>','—':'\\<comment>'}
src = open(sys.argv[1], encoding='utf-8').read()
out = []
for ch in src:
    if ord(ch) < 128: out.append(ch)
    elif ch in M: out.append(M[ch])
    else: sys.exit('unknown char %r' % ch)
open(sys.argv[2], 'w', encoding='ascii').write(''.join(out))

(* ========================================================================= *)
(* Tools for the two exhaustive searches of the signature (3,4,7)            *)
(* (Beal/beal_klein_sieve_a.ml and Beal/beal_klein_sieve_b.ml): a search     *)
(* over a tree of residue classes proved as one chain of equivalences.       *)
(*                                                                           *)
(* The method. A statement !x. x in range ==> Q x is proved from kills       *)
(*      beal_klein_sieve_kill K Q   (Q holds on the whole class K)           *)
(* along a tree of classes: a class is given by its path u, the list of its  *)
(* digits (deepest first), and a class function cl rr u for the list rr of   *)
(* the radices of the levels (deepest first).                                *)
(* - beal_klein_sieve_allz cl Q rr u: Q holds on the class with path u.      *)
(* - beal_klein_sieve_stz cl Q rr u: Q holds on all classes that come        *)
(*   before the class with path u in the depth-first order of the tree       *)
(*   (for each level, on the earlier children of the class above).           *)
(* The proof of a row is a single chain of states stz: the kill of a class   *)
(* (dead as a whole, or a single member) moves the state past it             *)
(* (BEAL_KLEIN_SIEVE_STZ_STEP); entering a class and leaving it after its    *)
(* last child are equivalences without hypothesis (BEAL_KLEIN_SIEVE_STZ_ZERO *)
(* and _STZ_CARRY); classes that are not dead are never touched otherwise.   *)
(* The lemmas "the kill F gives state = next state" are theorems F |- s = s' *)
(* in a free predicate variable Q, shared by all rows; a kill of a row costs *)
(* three primitive inferences (DEDUCT_ANTISYM_RULE and EQ_MP twice), all on  *)
(* terms that are physically shared. Lemmas for a class are instances (INST) *)
(* of lemmas in the path variable u; the parts that do not depend on u are   *)
(* wrapped in abstractions over u, which the kernel substitution skips.      *)
(*                                                                           *)
(* Contents: the definitions and lemmas of the chain; the members of a list  *)
(* constant; arithmetic modulo p on numerals by chains (tables of x + y,     *)
(* x * y, x modulo p); congruences of integer terms; arithmetic on integer   *)
(* literals; polynomials modulo p as terms evaluated by the tables; the      *)
(* OCaml functions (values beal_ks_...).                                     *)
(*                                                                           *)
(* Costs to know (measured): a primitive inference 0.2 to 0.3                *)
(* microseconds, MP about 1; INST about 0.02 per node of the theorem, so a   *)
(* lemma is instantiated in stages and big closed subterms are kept out of   *)
(* it; INST under a binder also runs through the substituted terms (test of  *)
(* variable capture); a quotation inside a function is parsed at each call.  *)
(*                                                                           *)
(* Priority: num (integer quantities are annotated).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 57 of the 59 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The chain: definitions.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_kill = new_definition
 `beal_klein_sieve_kill (K:A->bool) (Q:A->bool) <=> !x. K x ==> Q x`;;

let beal_klein_sieve_allz = new_definition
 `beal_klein_sieve_allz (cl:(R)list->(num)list->A->bool) (Q:A->bool)
                        (rr:(R)list) (u:(num)list) <=>
        !x. cl rr u x ==> Q x`;;

let beal_klein_sieve_stz = define
 `(beal_klein_sieve_stz (cl:(R)list->(num)list->A->bool) (Q:A->bool)
                        [] (u:(num)list) <=> T) /\
  (beal_klein_sieve_stz cl Q (CONS r rr) u <=>
        beal_klein_sieve_stz cl Q rr (TL u) /\
        !e. e < HD u
            ==> beal_klein_sieve_allz cl Q (CONS r rr) (CONS e (TL u)))`;;

let beal_klein_sieve_upto = new_definition
 `beal_klein_sieve_upto (P:num->bool) (n:num) <=> !i. i < n ==> P i`;;

(* ------------------------------------------------------------------------- *)
(* The chain: lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_STZ_CONS = prove
 (`!(cl:(R)list->(num)list->A->bool) Q r rr d u.
        beal_klein_sieve_stz cl Q (CONS r rr) (CONS d u) <=>
        beal_klein_sieve_stz cl Q rr u /\
        !e. e < d ==> beal_klein_sieve_allz cl Q (CONS r rr) (CONS e u)`,
  REWRITE_TAC[beal_klein_sieve_stz; HD; TL]);;

let BEAL_KLEIN_SIEVE_STZ_STEP = prove
 (`!(cl:(R)list->(num)list->A->bool) Q r rr d u.
        beal_klein_sieve_allz cl Q (CONS r rr) (CONS d u)
        ==> (beal_klein_sieve_stz cl Q (CONS r rr) (CONS d u) <=>
             beal_klein_sieve_stz cl Q (CONS r rr) (CONS (SUC d) u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_CONS]);;

let BEAL_KLEIN_SIEVE_STZ_ZERO = prove
 (`!(cl:(R)list->(num)list->A->bool) Q r rr u.
        beal_klein_sieve_stz cl Q (CONS r rr) (CONS 0 u) <=>
        beal_klein_sieve_stz cl Q rr u`,
  REWRITE_TAC[BEAL_KLEIN_SIEVE_STZ_CONS; LT]);;

let BEAL_KLEIN_SIEVE_STZ_CARRY = prove
 (`!(cl:(R)list->(num)list->A->bool) Q n r r' rr d u.
        (!x. cl (CONS r' rr) (CONS d u) x <=>
             ?e. e < n /\ cl (CONS r (CONS r' rr)) (CONS e (CONS d u)) x)
        ==> (beal_klein_sieve_stz cl Q (CONS r (CONS r' rr))
                                  (CONS n (CONS d u)) <=>
             beal_klein_sieve_stz cl Q (CONS r' rr) (CONS (SUC d) u))`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_STZ_CONS; beal_klein_sieve_allz]);;

let BEAL_KLEIN_SIEVE_STZ_FINAL = prove
 (`!(cl:(R)list->(num)list->A->bool) Q n r.
        (!x. cl [] [] x <=> ?e. e < n /\ cl [r] [e] x)
        ==> beal_klein_sieve_stz cl Q [r] [n]
        ==> !x. cl [] [] x ==> Q x`,
  ASM_SMT_TAC[beal_klein_sieve_stz;
    beal_klein_sieve_allz]);;

let BEAL_KLEIN_SIEVE_STZ_START = prove
 (`!(cl:(R)list->(num)list->A->bool) Q r.
        beal_klein_sieve_stz cl Q [r] [0]`,
  REWRITE_TAC[BEAL_KLEIN_SIEVE_STZ_CONS; beal_klein_sieve_stz; LT]);;

let BEAL_KLEIN_SIEVE_UPTO_0 = prove
 (`!P. beal_klein_sieve_upto P 0`,
  REWRITE_TAC[beal_klein_sieve_upto; LT]);;

let BEAL_KLEIN_SIEVE_UPTO_SUC = prove
 (`!P k k1. beal_klein_sieve_upto P k ==> P k ==> SUC k = k1
            ==> beal_klein_sieve_upto P k1`,
  ASM_SMT_TAC[beal_klein_sieve_upto]);;

(* the members of a list constant: the quantifier is hidden in a definition, *)
(* so that the instances of the step have no bound variable (an instance     *)
(* with a long list under a binder costs a pass over the list)               *)

let beal_klein_sieve_sublist = new_definition
 `beal_klein_sieve_sublist (t:(A)list) (l:(A)list) <=>
        !y. MEM y t ==> MEM y l`;;

let BEAL_KLEIN_SIEVE_SUBLIST_REFL = prove
 (`!l:(A)list. beal_klein_sieve_sublist l l`,
  REWRITE_TAC[beal_klein_sieve_sublist]);;

let BEAL_KLEIN_SIEVE_MEMSTEP = prove
 (`!(h:A) t l. beal_klein_sieve_sublist (CONS h t) l
               ==> MEM h l /\ beal_klein_sieve_sublist t l`,
  REWRITE_TAC[beal_klein_sieve_sublist; MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic modulo p on numerals, by chains.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_ADD0 = prove
 (`!p t. t < p ==> (0 + t) MOD p = t`,
  SIMP_TAC[ADD_CLAUSES; MOD_LT]);;

let BEAL_KLEIN_SIEVE_ADDS = prove
 (`!p t a z a1 z1.
        (a + t) MOD p = z ==> SUC a = a1 ==> SUC z = z1 ==> z1 < p
        ==> (a1 + t) MOD p = z1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `(a + t) DIV p` THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_ADDW = prove
 (`!p t a z a1.
        (a + t) MOD p = z ==> SUC a = a1 ==> SUC z = p
        ==> (a1 + t) MOD p = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `SUC((a + t) DIV p)` THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_MUL0 = prove
 (`!p mu. (mu * 0) MOD p = 0`,
  REWRITE_TAC[MULT_CLAUSES; MOD_0]);;

let BEAL_KLEIN_SIEVE_MULS = prove
 (`!p mu d t d1 t1.
        (mu * d) MOD p = t ==> SUC d = d1 ==> (t + mu) MOD p = t1
        ==> (mu * d1) MOD p = t1`,
  ASM_SMT_TAC[MULT_CLAUSES; ADD_SYM; MOD_ADD_MOD; MOD_MOD_REFL]);;

let BEAL_KLEIN_SIEVE_MODS = prove
 (`!p x z x1 z1.
        x MOD p = z ==> SUC x = x1 ==> SUC z = z1 ==> z1 < p
        ==> x1 MOD p = z1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `x DIV p` THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_MODW = prove
 (`!p x z x1.
        x MOD p = z ==> SUC x = x1 ==> SUC z = p ==> x1 MOD p = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `SUC(x DIV p)` THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_RESID = prove
 (`!p a mu d td s x m.
        m MOD p = mu /\ (mu * d) MOD p = td /\ (a + td) MOD p = s /\
        x MOD p = a
        ==> (x + m * d) MOD p = s`,
  ASM_SMT_TAC[MOD_MULT_LMOD; MOD_ADD_MOD]);;

(* ------------------------------------------------------------------------- *)
(* Classes of natural numbers by mixed-radix digits: the class with the path *)
(* u for the radices rr consists of the k < n whose digits are u; its        *)
(* modulus is mm rr and its value val1 rr u.                                 *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_mm = define
 `(beal_klein_sieve_mm [] = 1) /\
  (beal_klein_sieve_mm (CONS r rr) = r * beal_klein_sieve_mm rr)`;;

let beal_klein_sieve_val1 = define
 `(beal_klein_sieve_val1 [] (u:(num)list) = 0) /\
  (beal_klein_sieve_val1 (CONS r rr) u =
     beal_klein_sieve_val1 rr (TL u) + beal_klein_sieve_mm rr * HD u)`;;

let beal_klein_sieve_cl1 = define
 `(beal_klein_sieve_cl1 (n:num) [] (u:(num)list) (k:num) <=> k < n) /\
  (beal_klein_sieve_cl1 n (CONS r rr) u k <=>
     beal_klein_sieve_cl1 n rr (TL u) k /\
     (k DIV beal_klein_sieve_mm rr) MOD r = HD u)`;;

let BEAL_KLEIN_SIEVE_VAL1_CONS = prove
 (`!r rr d u. beal_klein_sieve_val1 (CONS r rr) (CONS d u) =
              beal_klein_sieve_val1 rr u + beal_klein_sieve_mm rr * d`,
  REWRITE_TAC[beal_klein_sieve_val1; HD; TL]);;

let BEAL_KLEIN_SIEVE_CL1_CONS = prove
 (`!n r rr d u k.
        beal_klein_sieve_cl1 n (CONS r rr) (CONS d u) k <=>
        beal_klein_sieve_cl1 n rr u k /\
        (k DIV beal_klein_sieve_mm rr) MOD r = d`,
  REWRITE_TAC[beal_klein_sieve_cl1; HD; TL]);;

let BEAL_KLEIN_SIEVE_CL1_LT = prove
 (`!n rr u k. beal_klein_sieve_cl1 n rr u k ==> k < n`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[beal_klein_sieve_cl1]);;

let BEAL_KLEIN_SIEVE_CL1_VAL = prove
 (`!n rr u k. beal_klein_sieve_cl1 n rr u k
              ==> k MOD beal_klein_sieve_mm rr = beal_klein_sieve_val1 rr u`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[beal_klein_sieve_cl1; beal_klein_sieve_mm;
              beal_klein_sieve_val1; MOD_1] THEN
  ASM_SMT_TAC[MOD_MULT_MOD]);;

let BEAL_KLEIN_SIEVE_CL1_REF = prove
 (`!n r rr u k.
        ~(r = 0)
        ==> (beal_klein_sieve_cl1 n rr u k <=>
             ?e. e < r /\ beal_klein_sieve_cl1 n (CONS r rr) (CONS e u) k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_KLEIN_SIEVE_CL1_CONS] THEN
  ASM_MESON_TAC[MOD_LT_EQ]);;

let BEAL_KLEIN_SIEVE_VAL1_STEP = prove
 (`!p r rr mu d td a a' u.
        beal_klein_sieve_mm rr MOD p = mu
        ==> (mu * d) MOD p = td
        ==> (a + td) MOD p = a'
        ==> beal_klein_sieve_val1 rr u MOD p = a
        ==> beal_klein_sieve_val1 (CONS r rr) (CONS d u) MOD p = a'`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_VAL1_CONS; BEAL_KLEIN_SIEVE_RESID]);;

let BEAL_KLEIN_SIEVE_CL1_RES = prove
 (`!n rr u k p t.
        beal_klein_sieve_cl1 n rr u k /\ beal_klein_sieve_mm rr = p * t
        ==> k MOD p = beal_klein_sieve_val1 rr u MOD p`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_CL1_VAL; MOD_MOD]);;

let BEAL_KLEIN_SIEVE_CL1_ALL = prove
 (`!n rr u k.
        beal_klein_sieve_cl1 n rr u k /\ beal_klein_sieve_mm rr = n
        ==> k = beal_klein_sieve_val1 rr u`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_CL1_VAL; BEAL_KLEIN_SIEVE_CL1_LT; MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* From facts on natural numbers to congruences of integers.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_MOD_CONG = prove
 (`!k p s. k MOD p = s ==> ((&k:int) == &s) (mod &p)`,
  ASM_SMT_TAC[num_congruent; CONG; MOD_MOD_REFL]);;

let BEAL_KLEIN_SIEVE_SHIFT_CONG = prove
 (`!n k s c s':int.
        (k == s) (mod n) /\ (s - c == s') (mod n) ==> (k - c == s') (mod n)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_CG_ADD0 = prove
 (`!p x y z. (x + y) MOD p = z ==> ((&x:int) + &y == &z) (mod &p)`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_MOD_CONG]);;

let BEAL_KLEIN_SIEVE_CG_MUL0 = prove
 (`!p x y z. (x * y) MOD p = z ==> ((&x:int) * &y == &z) (mod &p)`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_MOD_CONG; INT_OF_NUM_MUL]);;

let BEAL_KLEIN_SIEVE_CG_ADD = prove
 (`!p X Y x y z.
        (X:int == &x) (mod &p) ==> (Y:int == &y) (mod &p)
        ==> (x + y) MOD p = z
        ==> (X + Y == &z) (mod &p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_KLEIN_SIEVE_CG_ADD0) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`(&z):int`,`z:int`) THEN SPEC_TAC(`(&y):int`,`y:int`) THEN
  SPEC_TAC(`(&x):int`,`x:int`) THEN SPEC_TAC(`(&p):int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_CG_MUL = prove
 (`!p X Y x y z.
        (X:int == &x) (mod &p) ==> (Y:int == &y) (mod &p)
        ==> (x * y) MOD p = z
        ==> (X * Y == &z) (mod &p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_KLEIN_SIEVE_CG_MUL0) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`(&z):int`,`z:int`) THEN SPEC_TAC(`(&y):int`,`y:int`) THEN
  SPEC_TAC(`(&x):int`,`x:int`) THEN SPEC_TAC(`(&p):int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_CG_SUB = prove
 (`!p X Y x y z.
        (X:int == &x) (mod &p) ==> (Y:int == &y) (mod &p)
        ==> (z + y) MOD p = x
        ==> (X - Y == &z) (mod &p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_KLEIN_SIEVE_CG_ADD0) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`(&z):int`,`z:int`) THEN SPEC_TAC(`(&y):int`,`y:int`) THEN
  SPEC_TAC(`(&x):int`,`x:int`) THEN SPEC_TAC(`(&p):int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_CG_POW1 = prove
 (`!p X x. (X:int == &x) (mod &p) ==> (X pow 1 == &x) (mod &p)`,
  REWRITE_TAC[INT_POW_1]);;

let BEAL_KLEIN_SIEVE_CG_POWS = prove
 (`!p X x e v e1 v1.
        (X:int pow e == &v) (mod &p) ==> (X == &x) (mod &p) ==> SUC e = e1
        ==> (v * x) MOD p = v1
        ==> (X pow e1 == &v1) (mod &p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_KLEIN_SIEVE_CG_MUL0) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[INT_POW] THEN
  SPEC_TAC(`(X:int) pow e`,`w:int`) THEN
  SPEC_TAC(`(&v1):int`,`z:int`) THEN SPEC_TAC(`(&v):int`,`y:int`) THEN
  SPEC_TAC(`(&x):int`,`x:int`) THEN SPEC_TAC(`(&p):int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_NEGC = prove
 (`!p t nt. (t + nt) MOD p = 0 ==> ((&nt:int) == -- &t) (mod &p)`,
  ASM_SMT_TAC[BEAL_KLEIN_SIEVE_CG_ADD0; int_congruent]);;

let BEAL_KLEIN_SIEVE_CG_NEG = prove
 (`!p n k. (n + k) MOD p = 0 ==> (--(&n:int) == &k) (mod &p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_KLEIN_SIEVE_NEGC) THEN
  SPEC_TAC(`(&k):int`,`k:int`) THEN SPEC_TAC(`(&n):int`,`n:int`) THEN
  SPEC_TAC(`(&p):int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_OFFG_INT = prove
 (`!n x xr x' off oo:int.
        (x == xr) (mod n) /\ (off == oo) (mod n) /\ (x' + oo == xr) (mod n)
        ==> (x - off == x') (mod n)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_OFFG = prove
 (`!p x xr x' off oo.
        x MOD p = xr ==> off MOD p = oo ==> (x' + oo) MOD p = xr
        ==> ((&x:int) - &off == &x') (mod &p)`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[BEAL_KLEIN_SIEVE_OFFG_INT;
    BEAL_KLEIN_SIEVE_MOD_CONG; BEAL_KLEIN_SIEVE_CG_ADD0]);;

(* the residue of a shifted number *)

let BEAL_KLEIN_SIEVE_SHIFT_RES = prove
 (`!p off a a' x.
        a < p /\ ((&a:int) - &off == &a') (mod &p)
        ==> (((&x:int) - &off == &a') (mod &p) <=> x MOD p = a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x MOD p = a <=> ((&x:int) == &a) (mod &p)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM num_congruent; CONG; MOD_LT];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`(&a'):int`,`a':int`) THEN SPEC_TAC(`(&a):int`,`a:int`) THEN
  SPEC_TAC(`(&x):int`,`x:int`) THEN SPEC_TAC(`(&off):int`,`h:int`) THEN
  SPEC_TAC(`(&p):int`,`n:int`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_SIEVE_SHIFT_MOD = prove
 (`!p off x x'.
        ((&x:int) - &off == &x') (mod &p)
        ==> ((&(x MOD p):int) - &off == &x') (mod &p)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:num`; `p:num`] CONG_MOD) THEN
  REWRITE_TAC[num_congruent] THEN
  SPEC_TAC(`(&(x MOD p)):int`,`y:int`) THEN
  SPEC_TAC(`(&x'):int`,`x':int`) THEN SPEC_TAC(`(&x):int`,`x:int`) THEN
  SPEC_TAC(`(&off):int`,`h:int`) THEN SPEC_TAC(`(&p):int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic on integer literals.                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_SIEVE_IADD = prove
 (`(!m n s. m + n = s ==> (&m:int) + &n = &s) /\
   (!m n s. m + n = s ==> --(&m:int) + -- &n = -- &s) /\
   (!m n d. n + d = m ==> (&m:int) + -- &n = &d) /\
   (!m n d. m + d = n ==> (&m:int) + -- &n = -- &d) /\
   (!m n d. m + d = n ==> --(&m:int) + &n = &d) /\
   (!m n d. n + d = m ==> --(&m:int) + &n = -- &d)`,
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_ISUB = prove
 (`(!m n d. n + d = m ==> (&m:int) - &n = &d) /\
   (!m n d. m + d = n ==> (&m:int) - &n = -- &d) /\
   (!m n s. m + n = s ==> (&m:int) - -- &n = &s) /\
   (!m n s. m + n = s ==> --(&m:int) - &n = -- &s) /\
   (!m n d. m + d = n ==> --(&m:int) - -- &n = &d) /\
   (!m n d. n + d = m ==> --(&m:int) - -- &n = -- &d)`,
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_SIEVE_IMUL = prove
 (`(!m n s. m * n = s ==> (&m:int) * &n = &s) /\
   (!m n s. m * n = s ==> --(&m:int) * &n = -- &s) /\
   (!m n s. m * n = s ==> (&m:int) * -- &n = -- &s) /\
   (!m n s. m * n = s ==> --(&m:int) * -- &n = &s) /\
   (!m s. m * m = s ==> (&m:int) pow 2 = &s)`,
  ASM_SMT_TAC[INT_OF_NUM_MUL; INT_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* The OCaml side: numerals, small rules.                                    *)
(* ------------------------------------------------------------------------- *)

let beal_ks_dummy = TRUTH;;
let beal_ks_poolsize = 4096;;
let beal_ks_nums = Array.init beal_ks_poolsize mk_small_numeral;;
let beal_ks_num x =
  if x < beal_ks_poolsize then beal_ks_nums.(x) else mk_small_numeral x;;
let beal_ks_nvar s = mk_var(s,`:num`);;
let beal_ks_iv s = mk_var(s,`:int`);;
let beal_ks_emod x n = let r = x mod n in if r < 0 then r + n else r;;

let beal_ks_mod_tm = `(MOD):num->num->num`
and beal_ks_add_tm = `(+):num->num->num`
and beal_ks_mul_tm = `( * ):num->num->num`
and beal_ks_lt_tm = `(<):num->num->bool`
and beal_ks_ofnum_tm = `int_of_num`
and beal_ks_isub = `int_sub`;;

let beal_ks_ilit x = mk_comb(beal_ks_ofnum_tm,beal_ks_num x);;
let beal_ks_int x = mk_intconst(Num.num_of_int x);;

let beal_ks_uv = `u:(num)list` and beal_ks_nil = `[]:(num)list`;;
let beal_ks_cons = `CONS:num->(num)list->(num)list`;;
let beal_ks_consd =
  let a = Array.init 256 (fun d -> mk_comb(beal_ks_cons,beal_ks_num d)) in
  fun d -> a.(d);;

(* |- SUC d = d' *)

let beal_ks_suc =
  let memo = Array.make beal_ks_poolsize beal_ks_dummy and suc_tm = `SUC` in
  fun k ->
    if memo.(k) != beal_ks_dummy then memo.(k) else
    let th = NUM_SUC_CONV(mk_comb(suc_tm,beal_ks_num k)) in
    (memo.(k) <- th; th);;

(* PROVE_HYP without the search for the hypothesis *)

let beal_ks_cut ath bth = EQ_MP (DEDUCT_ANTISYM_RULE ath bth) ath;;

(* a kill: from H |- F, F |- s = s' and H |- s to H |- s' *)

let beal_ks_kill fact lem st =
  EQ_MP (EQ_MP (DEDUCT_ANTISYM_RULE fact lem) fact) st;;

let beal_ks_conjuncts th k =
  let a = Array.make k th in
  let cur = ref th in
  for i = 0 to k - 2 do
    a.(i) <- CONJUNCT1 (!cur); cur := CONJUNCT2 (!cur)
  done;
  a.(k - 1) <- !cur; a;;

let beal_ks_squares =
  let memo : (int,bool array) Hashtbl.t = Hashtbl.create 50 in
  fun m -> try Hashtbl.find memo m with Not_found ->
    let a = Array.make m false in
    for i = 0 to m - 1 do a.(i * i mod m) <- true done;
    Hashtbl.add memo m a; a;;

(* |- beal_klein_sieve_upto p n from the theorems |- p k (k < n), where p is *)
(* an abstraction and the theorems are given in beta-reduced form            *)

let beal_ks_upto =
  let pv = `P:num->bool` and kv = beal_ks_nvar "k" and k1v = beal_ks_nvar "k1" in
  let u0 = SPEC_ALL BEAL_KLEIN_SIEVE_UPTO_0
  and us = SPEC_ALL BEAL_KLEIN_SIEVE_UPTO_SUC in
  fun p n (f:int -> thm) ->
    let us' = INST [p,pv] us in
    let th = ref (INST [p,pv] u0) in
    for k = 0 to n - 1 do
      let kt = beal_ks_num k in
      let pk = EQ_MP (SYM(BETA_CONV(mk_comb(p,kt)))) (f k) in
      th := MP (MP (MP (INST [kt,kv; beal_ks_num (k + 1),k1v] us') !th) pk)
               (beal_ks_suc k)
    done;
    !th;;

(* the elements x of a list constant with |- MEM x c *)

let beal_ks_memtable def =
  let cst = lhand(concl def) in
  let els = dest_list(rand(concl def)) in
  let ty = type_of (hd els) in
  let step = INST_TYPE [ty,`:A`] (SPEC_ALL BEAL_KLEIN_SIEVE_MEMSTEP)
  and refl = INST_TYPE [ty,`:A`] (SPEC_ALL BEAL_KLEIN_SIEVE_SUBLIST_REFL) in
  let lty = mk_type("list",[ty]) in
  let hv = mk_var("h",ty) and tv = mk_var("t",lty)
  and lv = mk_var("l",lty) in
  let th0 = INST [cst,lv] refl in
  let inv0 = EQ_MP (AP_THM (AP_TERM (rator(rator(concl th0))) def) cst) th0 in
  let rec go inv tm acc =
    if is_const tm then List.rev acc else
    let h = rand(rator tm) and t = rand tm in
    let th = MP (INST [h,hv; t,tv; cst,lv] step) inv in
    go (CONJUNCT2 th) t ((h,CONJUNCT1 th) :: acc) in
  go inv0 (rand(concl def)) [];;

(* ------------------------------------------------------------------------- *)
(* Arithmetic modulo p on numerals: the tables.                              *)
(* ------------------------------------------------------------------------- *)

type beal_ks_mod = {
  mp : int;                                   (* the modulus                 *)
  mpt : term;                                 (* its numeral                 *)
  maddrow : thm array array;                  (* t, a: |- (a + t) MOD p = z  *)
  mmulrow : thm array array;                  (* mu, d: |- (mu * d) MOD p = t *)
  mlt : thm array};;                          (* z: |- z < p                 *)

let beal_ks_mods : (int,beal_ks_mod) Hashtbl.t = Hashtbl.create 100;;

let beal_ks_mod p =
  try Hashtbl.find beal_ks_mods p with Not_found ->
  let m = { mp = p; mpt = beal_ks_num p;
            maddrow = Array.make p [||];
            mmulrow = Array.make p [||];
            mlt = Array.make p beal_ks_dummy } in
  (Hashtbl.add beal_ks_mods p m; m);;

let beal_ks_ltp (m:beal_ks_mod) z =
  let a = m.mlt in
  if a.(z) != beal_ks_dummy then a.(z) else
  let th = EQT_ELIM(NUM_LT_CONV(mk_binop beal_ks_lt_tm (beal_ks_num z) m.mpt)) in
  (a.(z) <- th; th);;

(* the row t of the addition table: a -> |- (a + t) MOD p = z *)

let beal_ks_addrow =
  let pv = beal_ks_nvar "p" and tv = beal_ks_nvar "t" and av = beal_ks_nvar "a"
  and zv = beal_ks_nvar "z" and a1v = beal_ks_nvar "a1"
  and z1v = beal_ks_nvar "z1" in
  let add0 = SPEC_ALL BEAL_KLEIN_SIEVE_ADD0
  and adds = SPEC_ALL BEAL_KLEIN_SIEVE_ADDS
  and addw = SPEC_ALL BEAL_KLEIN_SIEVE_ADDW in
  fun (m:beal_ks_mod) t ->
    let row = m.maddrow.(t) in
    if Array.length row > 0 then row else
    let p = m.mp in
    let num = beal_ks_num in
    let row = Array.make p beal_ks_dummy in
    let pt = [m.mpt,pv; num t,tv] in
    row.(0) <- MP (INST pt add0) (beal_ks_ltp m t);
    let adds' = INST pt adds and addw' = INST pt addw in
    let z = ref t in
    for a = 0 to p - 2 do
      let z1 = !z + 1 in
      if z1 < p then
        (row.(a + 1) <-
           MP (MP (MP (MP (INST [num a,av; num (!z),zv; num (a + 1),a1v;
                                 num z1,z1v] adds')
                          row.(a)) (beal_ks_suc a)) (beal_ks_suc (!z)))
              (beal_ks_ltp m z1);
         z := z1)
      else
        (row.(a + 1) <-
           MP (MP (MP (INST [num a,av; num (!z),zv; num (a + 1),a1v] addw')
                      row.(a)) (beal_ks_suc a)) (beal_ks_suc (!z));
         z := 0)
    done;
    m.maddrow.(t) <- row; row;;

(* the row mu of the multiplication table: d -> |- (mu * d) MOD p = t, for   *)
(* d < max p 16                                                              *)

let beal_ks_mulrow =
  let pv = beal_ks_nvar "p" and muv = beal_ks_nvar "mu"
  and dv = beal_ks_nvar "d" and tv = beal_ks_nvar "t"
  and d1v = beal_ks_nvar "d1" and t1v = beal_ks_nvar "t1" in
  let mul0 = SPEC_ALL BEAL_KLEIN_SIEVE_MUL0
  and muls = SPEC_ALL BEAL_KLEIN_SIEVE_MULS in
  fun (m:beal_ks_mod) mu ->
    let row = m.mmulrow.(mu) in
    if Array.length row > 0 then row else
    let p = m.mp in
    let dmax = max p 16 in
    let num = beal_ks_num in
    let row = Array.make dmax beal_ks_dummy in
    let pm = [m.mpt,pv; num mu,muv] in
    row.(0) <- INST pm mul0;
    let muls' = INST pm muls in
    let addr = beal_ks_addrow m mu in
    let t = ref 0 in
    for d = 0 to dmax - 2 do
      let t1 = (!t + mu) mod p in
      row.(d + 1) <-
        MP (MP (MP (INST [num d,dv; num (!t),tv; num (d + 1),d1v; num t1,t1v]
                         muls')
                   row.(d)) (beal_ks_suc d)) addr.(!t);
      t := t1
    done;
    m.mmulrow.(mu) <- row; row;;

(* single facts: |- (x + y) MOD p = z, |- (x * y) MOD p = z for x, y < p;    *)
(* from the tables for p <= 127, else computed one by one                     *)

let beal_ks_direct : (int * int * int * int,thm) Hashtbl.t =
  Hashtbl.create 1000;;

let beal_ks_addf (m:beal_ks_mod) x y =
  if m.mp <= 127 then (beal_ks_addrow m y).(x) else
  try Hashtbl.find beal_ks_direct (0,m.mp,x,y) with Not_found ->
  let th = NUM_REDUCE_CONV
    (mk_binop beal_ks_mod_tm
       (mk_binop beal_ks_add_tm (beal_ks_num x) (beal_ks_num y)) m.mpt) in
  (Hashtbl.add beal_ks_direct (0,m.mp,x,y) th; th);;

let beal_ks_mulf (m:beal_ks_mod) x y =
  if m.mp <= 127 then (beal_ks_mulrow m x).(y) else
  try Hashtbl.find beal_ks_direct (1,m.mp,x,y) with Not_found ->
  let th = NUM_REDUCE_CONV
    (mk_binop beal_ks_mod_tm
       (mk_binop beal_ks_mul_tm (beal_ks_num x) (beal_ks_num y)) m.mpt) in
  (Hashtbl.add beal_ks_direct (1,m.mp,x,y) th; th);;

(* |- x MOD p = z for x < 256, by a chain *)

let beal_ks_resf =
  let pv = beal_ks_nvar "p" and xv = beal_ks_nvar "x" and zv = beal_ks_nvar "z"
  and x1v = beal_ks_nvar "x1" and z1v = beal_ks_nvar "z1" in
  let mods = SPEC_ALL BEAL_KLEIN_SIEVE_MODS
  and modw = SPEC_ALL BEAL_KLEIN_SIEVE_MODW in
  let memo : (int,thm array) Hashtbl.t = Hashtbl.create 100 in
  fun (m:beal_ks_mod) x ->
    let row =
      try Hashtbl.find memo m.mp with Not_found ->
      let p = m.mp in
      let num = beal_ks_num in
      let row = Array.make 256 beal_ks_dummy in
      row.(0) <- SPEC m.mpt MOD_0;
      let pt = [m.mpt,pv] in
      let mods' = INST pt mods and modw' = INST pt modw in
      let z = ref 0 in
      for x = 0 to 254 do
        let z1 = !z + 1 in
        if z1 < p then
          (row.(x + 1) <-
             MP (MP (MP (MP (INST [num x,xv; num (!z),zv; num (x + 1),x1v;
                                   num z1,z1v] mods')
                            row.(x)) (beal_ks_suc x)) (beal_ks_suc (!z)))
                (beal_ks_ltp m z1);
           z := z1)
        else
          (row.(x + 1) <-
             MP (MP (MP (INST [num x,xv; num (!z),zv; num (x + 1),x1v] modw')
                        row.(x)) (beal_ks_suc x)) (beal_ks_suc (!z));
           z := 0)
      done;
      Hashtbl.add memo p row; row in
    row.(x);;

(* |- n MOD p = z for a numeral n of any size *)

let beal_ks_bigres =
  let memo : (int * int,thm) Hashtbl.t = Hashtbl.create 100 in
  fun (m:beal_ks_mod) n ->
    try Hashtbl.find memo (m.mp,n) with Not_found ->
    let th = NUM_MOD_CONV(mk_binop beal_ks_mod_tm (mk_small_numeral n) m.mpt) in
    (Hashtbl.add memo (m.mp,n) th; th);;

let beal_ks_anyres (m:beal_ks_mod) n =
  if n < 256 then beal_ks_resf m n else beal_ks_bigres m n;;

(* |- (&x - &off == &x') (mod &p) for x < 256, x' the residue *)

let beal_ks_offf =
  let pv = beal_ks_nvar "p" and xv = beal_ks_nvar "x"
  and xrv = beal_ks_nvar "xr" and x'v = beal_ks_nvar "x'"
  and offv = beal_ks_nvar "off" and oov = beal_ks_nvar "oo" in
  let offg = SPEC_ALL BEAL_KLEIN_SIEVE_OFFG in
  fun (m:beal_ks_mod) x off ->
    let p = m.mp in
    let num = beal_ks_num in
    let xr = x mod p and oo = off mod p in
    let x' = beal_ks_emod (x - off) p in
    MP (MP (MP (INST [m.mpt,pv; num x,xv; num xr,xrv; num x',x'v;
                      mk_small_numeral off,offv; num oo,oov] offg)
               (beal_ks_resf m x)) (beal_ks_anyres m off))
       (beal_ks_addf m x' oo);;

(* ------------------------------------------------------------------------- *)
(* Congruences: |- (tm == &v) (mod &p) for integer terms built from          *)
(* literals &n and -- &n with +, -, * and pow.                               *)
(* ------------------------------------------------------------------------- *)

let beal_ks_cong =
  let pv = beal_ks_nvar "p" and xv = beal_ks_nvar "x" and yv = beal_ks_nvar "y"
  and zv = beal_ks_nvar "z" and ev = beal_ks_nvar "e"
  and vv = beal_ks_nvar "v" and e1v = beal_ks_nvar "e1"
  and v1v = beal_ks_nvar "v1" and kv = beal_ks_nvar "k"
  and sv = beal_ks_nvar "s"
  and bxv = `X:int` and byv = `Y:int` in
  let cadd = SPEC_ALL BEAL_KLEIN_SIEVE_CG_ADD
  and cmul = SPEC_ALL BEAL_KLEIN_SIEVE_CG_MUL
  and csub = SPEC_ALL BEAL_KLEIN_SIEVE_CG_SUB
  and cpow1 = SPEC_ALL BEAL_KLEIN_SIEVE_CG_POW1
  and cpows = SPEC_ALL BEAL_KLEIN_SIEVE_CG_POWS
  and clit = SPEC_ALL BEAL_KLEIN_SIEVE_MOD_CONG
  and cneg = SPEC_ALL BEAL_KLEIN_SIEVE_CG_NEG in
  let nv = beal_ks_nvar "n" in
  let powmemo : (int * int * int,thm * int) Hashtbl.t = Hashtbl.create 1000 in
  let negmemo : (int * int,thm) Hashtbl.t = Hashtbl.create 1000 in
  let rec cong (m:beal_ks_mod) tm =
    let p = m.mp in
    let num = beal_ks_num in
    match tm with
      Comb(Const("int_of_num",_),n) ->
        let nn = dest_small_numeral n in
        let v = nn mod p in
        (MP (INST [n,kv; m.mpt,pv; num v,sv] clit) (beal_ks_anyres m nn),v)
    | Comb(Const("int_neg",_),Comb(Const("int_of_num",_),n)) ->
        let nn = dest_small_numeral n in
        let v = (p - nn mod p) mod p in
        let th =
          try Hashtbl.find negmemo (p,nn) with Not_found ->
          (let th0 = INST [m.mpt,pv; n,nv; num v,kv] cneg in
           let th = MP th0 (NUM_REDUCE_CONV(lhand(lhand(concl th0)))) in
           Hashtbl.add negmemo (p,nn) th; th) in
        (th,v)
    | Comb(Comb(Const("int_pow",_),x),e) ->
        let en = dest_small_numeral e in
        let (thx,vx) = cong m x in
        let lit = (match x with Comb(Const("int_of_num",_),n) ->
                     dest_small_numeral n | _ -> -1) in
        let rec pw k =
          try (if lit < 0 then raise Not_found else
               Hashtbl.find powmemo (p,lit,k))
          with Not_found ->
          let res =
            if k = 1 then
              (MP (INST [m.mpt,pv; x,bxv; num vx,xv] cpow1) thx,vx)
            else
              let (thk,vk) = pw (k - 1) in
              let v1 = (vk * vx) mod p in
              (MP (MP (MP (MP (INST [m.mpt,pv; x,bxv; num vx,xv;
                                     num (k - 1),ev; num vk,vv; num k,e1v;
                                     num v1,v1v] cpows)
                              thk) thx) (beal_ks_suc (k - 1)))
                  (beal_ks_mulf m vk vx),v1) in
          (if lit >= 0 then Hashtbl.add powmemo (p,lit,k) res);
          res in
        pw en
    | Comb(Comb(Const("int_add",_),x),y) ->
        let (thx,vx) = cong m x and (thy,vy) = cong m y in
        let z = (vx + vy) mod p in
        (MP (MP (MP (INST [m.mpt,pv; x,bxv; y,byv; num vx,xv; num vy,yv;
                           num z,zv] cadd) thx) thy) (beal_ks_addf m vx vy),z)
    | Comb(Comb(Const("int_mul",_),x),y) ->
        let (thx,vx) = cong m x and (thy,vy) = cong m y in
        let z = (vx * vy) mod p in
        (MP (MP (MP (INST [m.mpt,pv; x,bxv; y,byv; num vx,xv; num vy,yv;
                           num z,zv] cmul) thx) thy) (beal_ks_mulf m vx vy),z)
    | Comb(Comb(Const("int_sub",_),x),y) ->
        let (thx,vx) = cong m x and (thy,vy) = cong m y in
        let z = (vx + p - vy) mod p in
        (MP (MP (MP (INST [m.mpt,pv; x,bxv; y,byv; num vx,xv; num vy,yv;
                           num z,zv] csub) thx) thy) (beal_ks_addf m z vy),z)
    | _ -> failwith "beal_ks_cong: unexpected term" in
  cong;;

(* ------------------------------------------------------------------------- *)
(* Evaluation of integer terms on literals.                                  *)
(* ------------------------------------------------------------------------- *)

(* arithmetic on integer literals &m and -- &m: the theorems               *)
(* |- x + y = z, |- x - y = z, |- x * y = z, |- x pow 2 = z for literals    *)
(* given as terms with their values                                          *)

let beal_ks_dest_int tm = Num.int_of_num(dest_intconst tm);;

let beal_ks_iarith =
  let mv = beal_ks_nvar "m" and nv = beal_ks_nvar "n" and sv = beal_ks_nvar "s"
  and dv = beal_ks_nvar "d" in
  let sp th = Array.of_list(map SPEC_ALL (CONJUNCTS th)) in
  let add = sp BEAL_KLEIN_SIEVE_IADD and sub = sp BEAL_KLEIN_SIEVE_ISUB
  and mul = sp BEAL_KLEIN_SIEVE_IMUL in
  let imul_c = `int_mul` in
  let mag x tm = if x >= 0 then rand tm else rand(rand tm) in
  let plus a b = NUM_ADD_CONV(mk_binop beal_ks_add_tm a b)
  and times a b = NUM_MULT_CONV(mk_binop beal_ks_mul_tm a b) in
  let sum lem m n =
    let th = plus m n in
    MP (INST [m,mv; n,nv; rand(concl th),sv] lem) th in
  (* n + d = m with d given by its value *)
  let dif lem m n small d =
    let dt = mk_small_numeral d in
    MP (INST [m,mv; n,nv; dt,dv] lem) (plus small dt) in
  let iadd x xt y yt =
    let m = mag x xt and n = mag y yt in
    if x >= 0 && y >= 0 then sum add.(0) m n
    else if x < 0 && y < 0 then sum add.(1) m n
    else if x >= 0 then
      (if x >= -y then dif add.(2) m n n (x + y)
       else dif add.(3) m n m (-(x + y)))
    else
      (if y >= -x then dif add.(4) m n m (x + y)
       else dif add.(5) m n n (-(x + y)))
  and isub x xt y yt =
    let m = mag x xt and n = mag y yt in
    if x >= 0 && y >= 0 then
      (if x >= y then dif sub.(0) m n n (x - y)
       else dif sub.(1) m n m (y - x))
    else if x >= 0 then sum sub.(2) m n
    else if y >= 0 then sum sub.(3) m n
    else
      (if -y >= -x then dif sub.(4) m n m (x - y)
       else dif sub.(5) m n n (y - x))
  and imul x xt y yt =
    if x = 0 || y = 0 then INT_MUL_CONV(mk_binop imul_c xt yt) else
    let m = mag x xt and n = mag y yt in
    let i = (if x >= 0 then 0 else 1) + (if y >= 0 then 0 else 2) in
    let th = times m n in
    MP (INST [m,mv; n,nv; rand(concl th),sv] mul.(i)) th
  and isq xt =
    let m = rand xt in
    let th = times m m in
    MP (INST [m,mv; rand(concl th),sv] mul.(4)) th in
  (iadd,isub,imul,isq);;

(* |- tm = literal for a term built from literals with +, -, *, pow; the     *)
(* second component is the value                                             *)

let beal_ks_ieval =
  let (iadd,isub,imul,isq) = beal_ks_iarith in
  let powmemo : (int * int,thm) Hashtbl.t = Hashtbl.create 2000 in
  let rec ev tm =
    match tm with
      Comb(Comb(Const("int_add",_) as f,x),y) -> bin f iadd (+) x y
    | Comb(Comb(Const("int_sub",_) as f,x),y) -> bin f isub (-) x y
    | Comb(Comb(Const("int_mul",_) as f,x),y) -> bin f imul ( * ) x y
    | Comb(Comb(Const("int_pow",_) as f,x),e) ->
        let (thx,vx) = ev x in
        let en = dest_small_numeral e in
        let th =
          try Hashtbl.find powmemo (vx,en) with Not_found ->
          (let th = INT_POW_CONV(mk_comb(mk_comb(f,rand(concl thx)),e)) in
           Hashtbl.add powmemo (vx,en) th; th) in
        (TRANS (AP_THM (AP_TERM f thx) e) th,
         beal_ks_dest_int(rand(concl th)))
    | _ -> (REFL tm,beal_ks_dest_int tm)
  and bin f op oc x y =
    let (thx,vx) = ev x and (thy,vy) = ev y in
    let th = op vx (rand(concl thx)) vy (rand(concl thy)) in
    (TRANS (MK_COMB(AP_TERM f thx,thy)) th,oc vx vy) in
  ev;;

(* the same for literals of any size, given as terms only: |- x + y = z,     *)
(* |- x - y = z, |- x * y = z and |- --x = z                                 *)

let beal_ks_narith =
  let mv = beal_ks_nvar "m" and nv = beal_ks_nvar "n" and sv = beal_ks_nvar "s"
  and dv = beal_ks_nvar "d" in
  let sp th = Array.of_list(map SPEC_ALL (CONJUNCTS th)) in
  let add = sp BEAL_KLEIN_SIEVE_IADD and sub = sp BEAL_KLEIN_SIEVE_ISUB
  and mul = sp BEAL_KLEIN_SIEVE_IMUL in
  let imul_c = `int_mul` and ineg_c = `int_neg` in
  let negneg = SPEC (mk_comb(beal_ks_ofnum_tm,nv)) INT_NEG_NEG in
  let dest tm =
    match tm with
      Comb(Const("int_neg",_),Comb(_,n)) -> (true,n)
    | Comb(_,n) -> (false,n)
    | _ -> failwith "beal_ks_narith" in
  let is0 n = (match n with Comb(_,Const("_0",_)) -> true | _ -> false) in
  let plus a b = NUM_ADD_CONV(mk_binop beal_ks_add_tm a b)
  and times a b = NUM_MULT_CONV(mk_binop beal_ks_mul_tm a b) in
  let sum lem m n =
    let th = plus m n in
    MP (INST [m,mv; n,nv; rand(concl th),sv] lem) th in
  (* lem1 has the hypothesis n + d = m, lem2 has m + d = n; eq1 says that    *)
  (* lem1 is to be used when m = n (the one whose result is not negative)    *)
  let dif lem1 lem2 eq1 m n =
    let vm = dest_numeral m and vn = dest_numeral n in
    if vm >/ vn || (eq1 && vm =/ vn) then
      (let d = mk_numeral (vm -/ vn) in
       MP (INST [m,mv; n,nv; d,dv] lem1) (plus n d))
    else
      (let d = mk_numeral (vn -/ vm) in
       MP (INST [m,mv; n,nv; d,dv] lem2) (plus m d)) in
  let iadd xt yt =
    let (xn,m) = dest xt and (yn,n) = dest yt in
    if xn then (if yn then sum add.(1) m n else dif add.(5) add.(4) false m n)
    else (if yn then dif add.(2) add.(3) true m n else sum add.(0) m n)
  and isub xt yt =
    let (xn,m) = dest xt and (yn,n) = dest yt in
    if xn then (if yn then dif sub.(5) sub.(4) false m n else sum sub.(3) m n)
    else (if yn then sum sub.(2) m n else dif sub.(0) sub.(1) true m n)
  and imul xt yt =
    let (xn,m) = dest xt and (yn,n) = dest yt in
    if is0 m || is0 n then INT_MUL_CONV(mk_binop imul_c xt yt) else
    let th = times m n in
    let i = (if xn then 1 else 0) + (if yn then 2 else 0) in
    MP (INST [m,mv; n,nv; rand(concl th),sv] mul.(i)) th
  and ineg xt =
    let (xn,m) = dest xt in
    if xn then INST [m,nv] negneg
    else if is0 m then INT_NEG_CONV(mk_comb(ineg_c,xt))
    else REFL(mk_comb(ineg_c,xt)) in
  (iadd,isub,imul,ineg);;

(* ------------------------------------------------------------------------- *)
(* Polynomials modulo p on numerals as terms: products, sums and steps of    *)
(* Horner's rule, each reduced modulo p. A term built from numerals with     *)
(* these three functions is evaluated by the tables: every step is one       *)
(* instance of a congruence rule and one transitivity (beal_ks_evm).         *)
(* ------------------------------------------------------------------------- *)

let beal_klein_sieve_mulm = new_definition
 `beal_klein_sieve_mulm (p:num) (x:num) (y:num) = (x * y) MOD p`;;

let beal_klein_sieve_addm = new_definition
 `beal_klein_sieve_addm (p:num) (x:num) (y:num) = (x + y) MOD p`;;

let beal_klein_sieve_hs = new_definition
 `beal_klein_sieve_hs (p:num) (x:num) (c:num) (u:num) = (u * x + c) MOD p`;;

let BEAL_KLEIN_SIEVE_HS = prove
 (`!p x c u w v.
        (u * x) MOD p = w ==> (w + c) MOD p = v
        ==> beal_klein_sieve_hs p x c u = v`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[beal_klein_sieve_hs] THEN
  CONV_TAC(BINOP_CONV MOD_DOWN_CONV) THEN REFL_TAC);;

type beal_ks_evt = {
  emod : beal_ks_mod;
  emul : thm array;                  (* x * p + y: |- mulm p x y = z         *)
  eadd : thm array;                  (* x * p + y: |- addm p x y = z         *)
  mutable ehs : thm array};;         (* (x * p + c) * p + u:                 *)
                                     (*   |- hs p x c u = z                  *)

let beal_ks_evt =
  let memo : (int,beal_ks_evt) Hashtbl.t = Hashtbl.create 100 in
  fun p ->
    try Hashtbl.find memo p with Not_found ->
    let e = { emod = beal_ks_mod p;
              emul = Array.make (p * p) beal_ks_dummy;
              eadd = Array.make (p * p) beal_ks_dummy;
              ehs = [||] } in
    (Hashtbl.add memo p e; e);;

let beal_ks_mulmf =
  let def = SPEC_ALL beal_klein_sieve_mulm in
  let pv = beal_ks_nvar "p" and xv = beal_ks_nvar "x" and yv = beal_ks_nvar "y" in
  fun (e:beal_ks_evt) x y ->
    let ix = x * e.emod.mp + y in
    let a = e.emul in
    if a.(ix) != beal_ks_dummy then a.(ix) else
    let th = TRANS (INST [e.emod.mpt,pv; beal_ks_num x,xv; beal_ks_num y,yv] def)
                   (beal_ks_mulf e.emod x y) in
    (a.(ix) <- th; th);;

let beal_ks_addmf =
  let def = SPEC_ALL beal_klein_sieve_addm in
  let pv = beal_ks_nvar "p" and xv = beal_ks_nvar "x" and yv = beal_ks_nvar "y" in
  fun (e:beal_ks_evt) x y ->
    let ix = x * e.emod.mp + y in
    let a = e.eadd in
    if a.(ix) != beal_ks_dummy then a.(ix) else
    let th = TRANS (INST [e.emod.mpt,pv; beal_ks_num x,xv; beal_ks_num y,yv] def)
                   (beal_ks_addf e.emod x y) in
    (a.(ix) <- th; th);;

let beal_ks_hsf =
  let lem = SPEC_ALL BEAL_KLEIN_SIEVE_HS in
  let v = beal_ks_nvar in
  let pv = v "p" and xv = v "x" and cv = v "c" and uv = v "u" and wv = v "w"
  and vv = v "v" in
  fun (e:beal_ks_evt) x c u ->
    let p = e.emod.mp in
    (if Array.length e.ehs = 0 then
       e.ehs <- Array.make (p * p * p) beal_ks_dummy);
    let ix = (x * p + c) * p + u in
    let a = e.ehs in
    if a.(ix) != beal_ks_dummy then a.(ix) else
    let num = beal_ks_num in
    let w = (u * x) mod p in
    let z = (w + c) mod p in
    let th = MP (MP (INST [e.emod.mpt,pv; num x,xv; num c,cv; num u,uv;
                           num w,wv; num z,vv] lem)
                    (beal_ks_mulf e.emod u x)) (beal_ks_addf e.emod w c) in
    (a.(ix) <- th; th);;

(* the value of a numeral *)

let beal_ks_dnum =
  let rec go tm =
    match tm with
      Const("_0",_) -> 0
    | Comb(Const("BIT0",_),r) -> 2 * go r
    | Comb(Const("BIT1",_),r) -> 2 * go r + 1
    | _ -> failwith "beal_ks_dnum" in
  fun tm -> match tm with
      Comb(Const("NUMERAL",_),r) -> go r
    | _ -> failwith "beal_ks_dnum";;

(* |- tm = z with the value z; for a numeral the theorem is beal_ks_dummy;   *)
(* the first two arguments of a step of Horner's rule are numerals. The      *)
(* left-hand side shares the subterms of tm, so that a later comparison      *)
(* with tm is short.                                                         *)

let rec beal_ks_evm (e:beal_ks_evt) tm =
  match tm with
    Comb(Comb(Comb(Comb(Const(_,_),_),x),c) as f,u) ->
      let vx = beal_ks_dnum x and vc = beal_ks_dnum c in
      let (thu,vu) = beal_ks_evm e u in
      let fact = beal_ks_hsf e vx vc vu in
      let v = (vu * vx + vc) mod e.emod.mp in
      if thu == beal_ks_dummy then (fact,v)
      else (TRANS (AP_TERM f thu) fact,v)
  | Comb(Comb(Comb(Const(name,_),_) as f,x) as fx,y) ->
      let (thx,vx) = beal_ks_evm e x and (thy,vy) = beal_ks_evm e y in
      let p = e.emod.mp in
      let (fact,v) =
        if String.unsafe_get name 17 = 'm' then
          (beal_ks_mulmf e vx vy,(vx * vy) mod p)
        else (beal_ks_addmf e vx vy,(vx + vy) mod p) in
      if thx == beal_ks_dummy then
        (if thy == beal_ks_dummy then (fact,v)
         else (TRANS (AP_TERM fx thy) fact,v))
      else if thy == beal_ks_dummy then
        (TRANS (AP_THM (AP_TERM f thx) y) fact,v)
      else (TRANS (MK_COMB(AP_TERM f thx,thy)) fact,v)
  | _ -> (beal_ks_dummy,beal_ks_dnum tm);;

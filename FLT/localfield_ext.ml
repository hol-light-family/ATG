(* ========================================================================= *)
(* Local fields, extensions: the completion of a Dedekind extension at a     *)
(* prime. Let g : r -> s be a monomorphism of Dedekind domains, Q a nonzero  *)
(* prime of s and P = {x | x IN r /\ g x IN Q} nonzero, with e =             *)
(* ramification_index (r,s) g Q and f = residue_degree (r,s) g Q finite. The *)
(* goal of this file is that the completion O_Q is free over O_P with basis  *)
(* the images of w_i t^j (i < f, j < e), for lifts w_i of a basis of s/Q     *)
(* over r/P and a uniformizer t of Q, so that the completed fields have      *)
(* degree e f. Completion is functorial (adic_completion_ring_hom of         *)
(* Algebra/ring_completion.ml), and the work at finite levels is in          *)
(* ANT/relative_split.ml: lifting and cancellation at an element of given    *)
(* valuation (DEDEKIND_VALUATION_LIFT_CANCEL), the valuations of images      *)
(* (IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING,                                  *)
(* RAMIFICATION_INDEX_IMAGE_SUBSET), the lifted residue basis                *)
(* (RESIDUE_DEGREE_LIFTED_BASIS), and the expansions modulo Q^(eN) in the    *)
(* w_i t^j with coefficients from r, which exist and are unique modulo P^N   *)
(* (DEDEKIND_EXTENSION_DIGITS). Section 1 passes to the limit: the images of *)
(* the t^j w_i form a free basis of O_Q over O_P                             *)
(* (DEDEKIND_ADIC_COMPLETION_FREE_BASIS). Section 2 passes to the fraction   *)
(* fields K_P and L_Q: the extension degree is e f                           *)
(* (DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE). Section 3 specializes to     *)
(* number fields, where the local degrees at the primes above p add up to    *)
(* the global degree (NUMBER_FIELD_RELATIVE_LOCAL_DEGREES).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

needs "ANT/relative_degree.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* The completion as a free module. Sums over k < e f are reindexed by the   *)
(* pairs (k MOD f,k DIV f) (RING_SUM_MOD_DIV of Library/ring_det.ml), and a  *)
(* combination in a completion is computed level by level from               *)
(* representatives (ADIC_COMPLETION_RING_SUM_COMPONENT). Taking digits at    *)
(* the levels e N then gives a free basis of O_Q over O_P via                *)
(* adic_completion_ring_hom, the images of the t^(k DIV f) w_(k MOD f) for k *)
(* < e f (DEDEKIND_ADIC_COMPLETION_FREE_BASIS). The standing facts about the *)
(* prime P below Q are PRIME_IDEAL_HOMOMORPHIC_PREIMAGE_CLAUSES.             *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_RING_SUM_COMPONENT = prove
 (`!s (Q:B->bool) (k:K->bool) U u y M.
        ring_ideal s Q /\ FINITE k /\
        (!i. i IN k ==> U i IN ring_carrier(adic_completion_ring s Q) /\
                        u i IN ring_carrier s /\ y i IN ring_carrier s /\
                        U i M = ring_coset s (ideal_pow s Q M) (u i))
        ==> ring_sum (adic_completion_ring s Q) k
             (\i. ring_mul (adic_completion_ring s Q) (U i)
                   (adic_completion_ring_map s Q (y i))) M =
            ring_coset s (ideal_pow s Q M)
             (ring_sum s k (\i. ring_mul s (u i) (y i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring s (Q:B->bool)`;
                 `quotient_ring s (ideal_pow s (Q:B->bool) M)`;
                 `\x:num->B->bool. x M`; `k:K->bool`; `U:K->num->B->bool`;
                 `\i:K. adic_completion_ring_map s (Q:B->bool) (y i)`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `quotient_ring s (ideal_pow s (Q:B->bool) M)`;
                 `ring_coset s (ideal_pow s (Q:B->bool) M)`; `k:K->bool`;
                 `u:K->B`; `y:K->B`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW;
    adic_completion_ring_map]);;

let PRIME_IDEAL_HOMOMORPHIC_PREIMAGE_CLAUSES = prove
 (`!r s (g:A->B) Q P.
        ring_homomorphism(r,s) g /\ prime_ideal s Q /\
        {x | x IN ring_carrier r /\ g x IN Q} = P
        ==> prime_ideal r P /\ ring_ideal r P /\ ring_ideal s Q /\
            IMAGE g P SUBSET Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[PRIME_IDEAL_HOMOMORPHIC_PREIMAGE];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN EXPAND_TAC "P" THEN SET_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_FREE_BASIS = prove
 (`!r s (g:A->B) Q P e (f:num) t (w:num->B).
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        e = ramification_index (r,s) g Q /\ ~(f = 0) /\
        t IN Q /\ ~(t IN ideal_pow s Q 2) /\
        (!i. i < f ==> w i IN ring_carrier s) /\
        (!y. y IN ring_carrier s
             ==> ?a. (!i. a i IN ring_carrier r) /\
                     ring_sub s y
                      (ring_sum s {i | i < f} (\i. ring_mul s (g(a i)) (w i)))
                     IN Q) /\
        (!a. (!i. a i IN ring_carrier r) /\
             ring_sum s {i | i < f} (\i. ring_mul s (g(a i)) (w i)) IN Q
             ==> !i. i < f ==> a i IN P)
        ==> free_basis (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g) (e * f)
             (\k. adic_completion_ring_map s Q
                   (ring_mul s (ring_pow s t (k DIV f)) (w (k MOD f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM)) THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL PRIME_IDEAL_HOMOMORPHIC_PREIMAGE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier r ==> (g:A->B) x IN ring_carrier s) /\
    (t:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DEDEKIND_RAMIFICATION_INDEX_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?E. !a:num->num->A.
          E a =
          ring_sum s {j:num | j < e}
           (\j. ring_mul s (ring_pow s t j)
                 (ring_sum s {i:num | i < f}
                   (\i. ring_mul s ((g:A->B)(a i j)) (w i))))`
  (X_CHOOSE_THEN `E:(num->num->A)->B` (LABEL_TAC "E" o GSYM)) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; EXISTS_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:num->num->A. (E:(num->num->A)->B) a IN ring_carrier s`
  ASSUME_TAC THENL
   [USE_THEN "E" (fun th -> REWRITE_TAC[GSYM th; RING_SUM]); ALL_TAC] THEN
  MP_TAC(SPEC_ALL DEDEKIND_EXTENSION_DIGITS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "indep")) THEN
  SUBGOAL_THEN `!k. k < e * f ==> k MOD f < f /\ k DIV f < e` ASSUME_TAC THENL
   [ASM_SMT_TAC[RDIV_LT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!M:num. M <= e * M` ASSUME_TAC THENL
   [GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `M = 1 * M:num`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!(c:num->num->A->bool) (A:num->num->num->A) M.
        (!k. k < e * f ==> c k IN ring_carrier(adic_completion_ring r P)) /\
        (!i j L. A i j L IN ring_carrier r) /\
        (!k L. k < e * f
               ==> c k L =
                   ring_coset r (ideal_pow r P L) (A (k MOD f) (k DIV f) L))
        ==> ring_coset s (ideal_pow s Q M) (E (\i j. A i j M)) =
            ring_sum (adic_completion_ring s Q) {k:num | k < e * f}
             (\k. ring_mul (adic_completion_ring s Q)
                   (adic_completion_ring_hom s Q (g:A->B) (c k))
                   (adic_completion_ring_map s Q
                     (ring_mul s (ring_pow s t (k DIV f)) (w (k MOD f))))) M`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`s:B ring`; `Q:B->bool`; `{k:num | k < e * f}`;
      `\k. adic_completion_ring_hom s Q (g:A->B) ((c:num->num->A->bool) k)`;
      `\k. (g:A->B)((A:num->num->num->A) (k MOD f) (k DIV f) M)`;
      `\k. ring_mul s (ring_pow s (t:B) (k DIV f)) (w (k MOD f))`; `M:num`]
     ADIC_COMPLETION_RING_SUM_COMPONENT) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
        ADIC_COMPLETION_RING_HOM_COMPONENT];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN SUBST1_TAC(SPECL [`e:num`; `f:num`] MULT_SYM) THEN
    MP_TAC(ISPECL
     [`s:B ring`; `f:num`; `e:num`;
      `\i j. ring_mul s ((g:A->B)((A:num->num->num->A) i j M))
                        (ring_mul s (ring_pow s (t:B) j) (w i))`]
     RING_SUM_MOD_DIV) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "E" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_POW; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. (!i j. (a:num->num->A) i j IN ring_carrier r) /\
          (!i j. b i j IN ring_carrier r)
          ==> (E:(num->num->A)->B) (\i j. ring_sub r (a i j) (b i j)) =
              ring_sub s (E a) (E b)`
  (LABEL_TAC "sublin") THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "E" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_SUB; GSYM RING_SUB_LDISTRIB; FINITE_NUMSEG_LT;
                 RING_MUL; RING_POW; RING_SUM; IN_ELIM_THM;
                 MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(r,s) (g:A->B)`)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[RING_SUM_EQ; RING_SUB_RDISTRIB];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; RING_MUL; RING_POW];
    X_GEN_TAC `y:num->B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a:num->num->num->A.
        !L. (!i j. a L i j IN ring_carrier r) /\
            (y:num->B->bool) (e * L) =
            ring_coset s (ideal_pow s Q (e * L)) (E (a L))`
    (X_CHOOSE_THEN `a:num->num->num->A` (LABEL_TAC "a")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN
     ASM_SMT_TAC[ADIC_COMPLETION_RING_COMPONENTS; RING_COSET_EQ;
       RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!L i j. i < f /\ j < e
              ==> ring_sub r ((a:num->num->num->A) (SUC L) i j) (a L i j) IN
                  ideal_pow r P L`
    (LABEL_TAC "acomp") THENL
     [X_GEN_TAC `L:num` THEN
      USE_THEN "indep" (MP_TAC o SPECL
       [`L:num`; `\i j. ring_sub r ((a:num->num->num->A) (SUC L) i j)
                                  (a L i j)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      USE_THEN "sublin" (MP_TAC o SPECL
       [`(a:num->num->num->A) (SUC L)`; `(a:num->num->num->A) L`]) THEN
      ASM_SMT_TAC[ADIC_COMPLETION_RING_COMPONENT_MONO; RING_COSET_EQ;
        RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    EXISTS_TAC
     `\k L. ring_coset r (ideal_pow r P L)
             ((a:num->num->num->A) L (k MOD f) (k DIV f))` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ADIC_COMPLETION_RING_ALT] THEN
      EXISTS_TAC `\L. (a:num->num->num->A) L (k MOD f) (k DIV f)` THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `M:num` THEN
    REMOVE_THEN "comp" (MP_TAC o SPECL
     [`\k L. ring_coset r (ideal_pow r P L)
              ((a:num->num->num->A) L (k MOD f) (k DIV f))`;
      `\i j L. (a:num->num->num->A) L i j`; `M:num`]) THEN
    ASM_SIMP_TAC[ETA_AX] THEN ASM_SMT_TAC[ADIC_COMPLETION_RING_COMPONENT_MONO];
    X_GEN_TAC `c:num->num->A->bool` THEN
    REWRITE_TAC[ADIC_COMPLETION_RING_EQ_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?A:num->num->A.
        !k L. A k L IN ring_carrier r /\
              (k < e * f ==> c k L = ring_coset r (ideal_pow r P L) (A k L))`
    (X_CHOOSE_THEN `A:num->num->A` (LABEL_TAC "A")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN
      ASM_MESON_TAC[ADIC_COMPLETION_RING_COMPONENTS; RING_0];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN X_GEN_TAC `L:num` THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`; `(c:num->num->A->bool) k`; `L:num`;
      `e * L:num`; `(A:num->num->A) k (e * L)`]
     ADIC_COMPLETION_RING_COMPONENT_MONO) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW] THEN
    REMOVE_THEN "indep" (MP_TAC o SPECL
     [`L:num`; `\i j. (A:num->num->A) (i + f * j) (e * L)`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REMOVE_THEN "comp" (MP_TAC o SPECL
       [`c:num->num->A->bool`; `\i j L. (A:num->num->A) (i + f * j) L`;
        `e * L:num`]) THEN
      ASM_SIMP_TAC[ONCE_REWRITE_RULE[ADD_SYM] DIVISION_SIMP;
                   RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW];
      DISCH_THEN(MP_TAC o SPECL [`k MOD f`; `k DIV f`]) THEN
      ASM_SIMP_TAC[ONCE_REWRITE_RULE[ADD_SYM] DIVISION_SIMP]]]);;

(* ------------------------------------------------------------------------- *)
(* The completed fields. A ring monomorphism with a free basis of size n > 0 *)
(* (FREE_BASIS_MONOMORPHISM), common denominators in a fraction field        *)
(* (FRACTION_FIELD_COMMON_DENOMINATOR), and the passage of a free basis to   *)
(* the fraction fields when every nonzero element of the bigger ring divides *)
(* a nonzero image (FREE_BASIS_FRACTION_FIELD_MAP). For Dedekind extensions  *)
(* e is nonzero (DEDEKIND_RAMIFICATION_INDEX_NONZERO) and every nonzero d of *)
(* O_Q divides some G c with c nonzero in O_P                                *)
(* (DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE), so with K_P = fraction_ring O_P *)
(* and L_Q = fraction_ring O_Q the map induced by adic_completion_ring_hom   *)
(* makes L_Q an extension of K_P of degree e f                               *)
(* (DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE).                              *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE = prove
 (`!r s (g:A->B) Q P d.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        d IN ring_carrier(adic_completion_ring s Q) /\
        ~(d = ring_0(adic_completion_ring s Q))
        ==> ?c z. c IN ring_carrier(adic_completion_ring r P) /\
                  ~(c = ring_0(adic_completion_ring r P)) /\
                  z IN ring_carrier(adic_completion_ring s Q) /\
                  ring_mul (adic_completion_ring s Q) d z =
                  adic_completion_ring_hom s Q g c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM)) THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL PRIME_IDEAL_HOMOMORPHIC_PREIMAGE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME t))))
   [`ring_monomorphism(r,adic_completion_ring r P)
                      (adic_completion_ring_map r (P:A->bool))`;
    `ring_monomorphism(s,adic_completion_ring s Q)
                      (adic_completion_ring_map s (Q:B->bool))`;
    `ring_monomorphism(r,s) (g:A->B)`] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "Gi")) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`]
    DEDEKIND_UNIFORMIZER_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`]
    ADIC_COMPLETION_UNIFORMIZER_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL];
    DISCH_THEN(MP_TAC o SPEC `d:num->B->bool` o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w:num->B->bool`
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?p:A. p IN P /\ ~(p = ring_0 r)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ (g:A->B) p IN Q` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `(p:A) IN P` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`; `m:num`]
    ADIC_COMPLETION_KERNEL_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\X. adic_completion_ring_map s Q (ring_pow s ((g:A->B) p) m) IN X`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map s (Q:B->bool) (ring_pow s ((g:A->B) p) m) IN
    ring_carrier(adic_completion_ring s Q) /\
    adic_completion_ring_map s (Q:B->bool) (ring_pow s ((g:A->B) p) m) m =
    ideal_pow s Q m`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_POW; adic_completion_ring_map; RING_COSET_EQ_IDEAL;
     RING_IDEAL_IDEAL_POW; RING_POW_IN_IDEAL_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->B->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_unit]) THEN
  MAP_EVERY EXISTS_TAC
   [`adic_completion_ring_map r P (ring_pow r (p:A) m)`;
    `ring_mul (adic_completion_ring s Q)
      (ring_inv (adic_completion_ring s Q) w) (z:num->B->bool)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW];
    MP_TAC(ISPECL [`r:A ring`; `adic_completion_ring r (P:A->bool)`;
                   `adic_completion_ring_map r (P:A->bool)`;
                   `ring_pow r (p:A) m`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    ALL_TAC] THEN
  USE_THEN "Gi" (fun th -> REWRITE_TAC[MATCH_MP th
   (SPEC `m:num` (MATCH_MP RING_POW (ASSUME `(p:A) IN ring_carrier r`)))]) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
   (ASSUME `ring_homomorphism(r,s) (g:A->B)`)] THEN
  MP_TAC(ISPECL [`adic_completion_ring s (Q:B->bool)`; `w:num->B->bool`]
    RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (R:C ring) w v = ring_1 R
    ==> ring_mul R (ring_mul R a w) (ring_mul R v z) = ring_mul R a z`) THEN
  ASM_SIMP_TAC[RING_INV; RING_POW]);;

let DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE = prove
 (`!r s (g:A->B) Q P e f k l h.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        e = ramification_index (r,s) g Q /\
        f = residue_degree (r,s) g Q /\ ~(f = 0) /\
        k = fraction_ring(adic_completion_ring r P) /\
        l = fraction_ring(adic_completion_ring s Q) /\
        h = fraction_field_map (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) l
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} o
              adic_completion_ring_hom s Q g)
        ==> ring_monomorphism
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g) /\
            ring_monomorphism(k,l) h /\
            (!x. x IN ring_carrier(adic_completion_ring r P)
                 ==> h(ring_fractionate (adic_completion_ring r P)
                        {a | ring_regular (adic_completion_ring r P) a} x) =
                     ring_fractionate (adic_completion_ring s Q)
                      {a | ring_regular (adic_completion_ring s Q) a}
                      (adic_completion_ring_hom s Q g x)) /\
            extension_degree (k,l) h = e * f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM)) THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL PRIME_IDEAL_HOMOMORPHIC_PREIMAGE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RESIDUE_DEGREE_LIFTED_BASIS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL DEDEKIND_RAMIFICATION_INDEX_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_DIVIDES_IMAGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_of_fractions] th))) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `adic_completion_ring s (Q:B->bool)`;
    `adic_completion_ring_hom s (Q:B->bool) (g:A->B)`; `e * f:num`;
    `\i. adic_completion_ring_map s (Q:B->bool)
          (ring_mul s (ring_pow s (t:B) (i DIV f)) (w (i MOD f)))`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a}`]
   FREE_BASIS_FRACTION_FIELD_MAP) THEN
  ASM_SMT_TAC[FREE_BASIS_EXTENSION_DEGREE;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM; FREE_BASIS_MONOMORPHISM;
                MULT_EQ_0; RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Number fields. For a homomorphism h : k -> l from a field k into a number *)
(* field l, a nonzero prime p of O_k and a prime P of O_l above p, the local *)
(* degree [L_P : K_p] is e(P|p) f(P|p) (NUMBER_FIELD_RELATIVE_LOCAL_DEGREE), *)
(* so the local degrees at the primes above p add up to [l : k]              *)
(* (NUMBER_FIELD_RELATIVE_LOCAL_DEGREES), by the relative fundamental        *)
(* identity NUMBER_FIELD_FUNDAMENTAL_IDENTITY of                             *)
(* ANT/relative_degree.ml.                                                   *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_RELATIVE_LOCAL_DEGREE = prove
 (`!k:A ring l:B ring h p P.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
        ==> extension_degree
              (fraction_ring(adic_completion_ring (ring_of_integers k) p),
               fraction_ring(adic_completion_ring (ring_of_integers l) P))
              (fraction_field_map
               (adic_completion_ring (ring_of_integers k) p,
                fraction_ring(adic_completion_ring (ring_of_integers k) p))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) p)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
               (fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers l) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers l) P) a} o
                adic_completion_ring_hom (ring_of_integers l) P h)) =
            ramification_index (ring_of_integers k,ring_of_integers l) h P *
            residue_degree (ring_of_integers k,ring_of_integers l) h P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_IDEAL_EXTENSION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\X. (P:B->bool) IN X` o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
            `h:A->B`; `P:B->bool`; `p:A->bool`;
            `ramification_index (ring_of_integers k,ring_of_integers l)
                                (h:A->B) P`;
            `residue_degree (ring_of_integers k,ring_of_integers l)
                            (h:A->B) P`]
    DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE)) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_MONOMORPHISM_RING_OF_INTEGERS;
               RING_OF_INTEGERS; ARITH_RULE `1 <= n ==> ~(n = 0)`]);;

let NUMBER_FIELD_RELATIVE_LOCAL_DEGREES = prove
 (`!k:A ring l:B ring h p.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> nsum {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. extension_degree
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (fraction_field_map
                    (adic_completion_ring (ring_of_integers k) p,
                     fraction_ring(adic_completion_ring (ring_of_integers k) p))
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p) a})
                    (fraction_ring(adic_completion_ring (ring_of_integers l) P))
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers l) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers l) P) a} o
                     adic_completion_ring_hom (ring_of_integers l) P h))) =
            extension_degree(k,l) h`,
  ASM_SIMP_TAC[NUMBER_FIELD_FUNDAMENTAL_IDENTITY;
    NUMBER_FIELD_RELATIVE_LOCAL_DEGREE]);;

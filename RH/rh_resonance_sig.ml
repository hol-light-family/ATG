(* ========================================================================= *)
(* Lane vectors of signals and the controller operation: the controlled      *)
(* permutation of lanes, its decomposition into sums and products, and its   *)
(* extension of scalars as a ring automorphism.                              *)
(*                                                                           *)
(*   rh_resonance_scramble pm x         the controlled permutation of lanes  *)
(*   rh_resonance_perm_entry r pm i j   the permutation entries of its       *)
(*                                      decomposition into sums and products *)
(*   rh_resonance_scramble_over r s n ph pm                                  *)
(*                                      its extension of scalars             *)
(*   rh_resonance_sig_map f x           the pointwise map of a signal        *)
(*   rh_resonance_lead x, rh_resonance_full x                                *)
(*                                      the lead and full components of a    *)
(*                                      paired pulse vector                  *)
(*                                                                           *)
(* Encoding. A signal on n lanes with labels in E and values in R is a       *)
(* function num->E->R, used on the lanes i < n; no constant is introduced.   *)
(* A controller is pm:E->num->num with pm e permutes the set of i < n for    *)
(* every label e; the inverse permutation is inverse (pm e), and the         *)
(* inverse controller is the function e |-> inverse(pm e).                   *)
(* Commutative rings are Library/ringtheory.ml rings r:R ring and s:S ring.  *)
(* The ring of label functions E -> R is product_ring (:E) (\e. r) and the   *)
(* ring of lane vectors over s is product_ring of the lanes i < n and s      *)
(* (EXTENSIONAL functions, ARB off the lanes). Sums over the lanes are       *)
(* ring_sum.                                                                 *)
(*                                                                           *)
(* rh_resonance_scramble_over takes the rings and the number of lanes as     *)
(* arguments and is RESTRICTION to the lanes;                                *)
(* RH_RESONANCE_SCRAMBLE_OVER_INV: rh_resonance_scramble_over of pm and of   *)
(* its inverse are mutually inverse ring isomorphisms.                       *)
(* RH_RESONANCE_MAP_SCRAMBLE is stated with RESTRICTION to the lanes on      *)
(* both sides. The typing is explicit: lane indices i < n, values of         *)
(* signals in the carrier, pm e a permutation of the lanes, ph a ring        *)
(* homomorphism (the name is ph: phi is a HOL constant).                     *)
(*                                                                           *)
(* Priority: prioritize_num; ring elements are typed.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The controller action.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_scramble = new_definition
 `rh_resonance_scramble (pm:E->num->num) (x:num->E->R) =
        \i e. x (inverse (pm e) i) e`;;

let RH_RESONANCE_SCRAMBLE_APPLY = prove
 (`!(pm:E->num->num) (x:num->E->R) i e.
        rh_resonance_scramble pm x i e = x (inverse (pm e) i) e`,
  REWRITE_TAC[rh_resonance_scramble]);;

let rh_resonance_sig_map = new_definition
 `rh_resonance_sig_map (f:R->S) (x:num->E->R) = \i e. f (x i e)`;;

let RH_RESONANCE_SIG_MAP_SCRAMBLE = prove
 (`!(f:R->S) (pm:E->num->num) x.
        rh_resonance_sig_map f (rh_resonance_scramble pm x) =
        rh_resonance_scramble pm (rh_resonance_sig_map f x)`,
  REWRITE_TAC[rh_resonance_sig_map; rh_resonance_scramble]);;

(* ------------------------------------------------------------------------- *)
(* Permutation entries.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_perm_entry = new_definition
 `rh_resonance_perm_entry (r:R ring) (pm:E->num->num) (i:num) (j:num) =
        \e. if j = inverse (pm e) i then ring_1 r else ring_0 r`;;

let RH_RESONANCE_INVERSE_IN = prove
 (`!(pm:E->num->num) n e i.
        (!e. pm e permutes {j | j < n}) /\ i < n
        ==> inverse (pm e) i < n /\ pm e i < n`,
  ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]);;

let RH_RESONANCE_SCRAMBLE_APPLY_EQ_SUM = prove
 (`!(r:R ring) n (pm:E->num->num) x i.
        (!e. pm e permutes {j | j < n}) /\
        (!j e. j < n ==> x j e IN ring_carrier r) /\ i < n
        ==> rh_resonance_scramble pm x i =
            \e. ring_sum r {j | j < n}
                  (\j. ring_mul r (rh_resonance_perm_entry r pm i j e)
                                  (x j e))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_scramble; rh_resonance_perm_entry; FUN_EQ_THM] THEN
  X_GEN_TAC `e:E` THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_INVERSE_IN) THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {j | j < n}
      (\j. if j = inverse ((pm:E->num->num) e) i
           then (x:num->E->R) (inverse (pm e) i) e else ring_0 r)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO]]);;

let RH_RESONANCE_SUM_PERM_ENTRY = prove
 (`!(r:R ring) n (pm:E->num->num) i.
        (!e. pm e permutes {j | j < n}) /\ i < n
        ==> (\e. ring_sum r {j | j < n}
                   (\j. rh_resonance_perm_entry r pm i j e)) =
            (\e. ring_1 r)`,
  ASM_SIMP_TAC[rh_resonance_perm_entry; RH_RESONANCE_INVERSE_IN;
    RING_SUM_DELTA; IN_ELIM_THM; RING_1]);;

let RH_RESONANCE_PERM_ENTRY_INV = prove
 (`!(r:R ring) n (pm:E->num->num) i j.
        (!e. pm e permutes {j | j < n})
        ==> rh_resonance_perm_entry r (\e. inverse (pm e)) i j =
            rh_resonance_perm_entry r pm j i`,
  ASM_SMT_TAC[rh_resonance_perm_entry; FUN_EQ_THM; PERMUTES_INVERSE_INVERSE;
    PERMUTES_INVERSE_EQ]);;

let RH_RESONANCE_PERM_ENTRY_MUL = prove
 (`!(r:R ring) (pm:E->num->num) i j l.
        (\e. ring_mul r (rh_resonance_perm_entry r pm i j e)
                        (rh_resonance_perm_entry r pm i l e)) =
        (if j = l then rh_resonance_perm_entry r pm i j else \e. ring_0 r)`,
  REWRITE_TAC[rh_resonance_perm_entry] THEN
  ASM_SMT_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars: rh_resonance_scramble_over.                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_scramble_over = new_definition
 `rh_resonance_scramble_over (r:R ring) (s:S ring) (n:num)
                             (ph:(E->R)->S) (pm:E->num->num) (x:num->S) =
        RESTRICTION {i | i < n}
          (\i. ring_sum s {j | j < n}
                 (\j. ring_mul s (ph (rh_resonance_perm_entry r pm i j))
                                 (x j)))`;;

let RH_RESONANCE_SCRAMBLE_OVER_APPLY = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) pm x i.
        i < n
        ==> rh_resonance_scramble_over r s n ph pm x i =
            ring_sum s {j | j < n}
              (\j. ring_mul s (ph (rh_resonance_perm_entry r pm i j)) (x j))`,
  SIMP_TAC[rh_resonance_scramble_over; RESTRICTION; IN_ELIM_THM]);;

let RH_RESONANCE_PROD_CARRIER = prove
 (`!(r:R ring) (f:E->R).
        f IN ring_carrier(product_ring (:E) (\e. r)) <=>
        !e. f e IN ring_carrier r`,
  REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM; EXTENSIONAL_UNIV;
              IN_UNIV]);;

let RH_RESONANCE_PROD_OPS = prove
 (`!(r:R ring).
        ring_0 (product_ring (:E) (\e. r)) = (\e. ring_0 r) /\
        ring_1 (product_ring (:E) (\e. r)) = (\e. ring_1 r) /\
        (!f g. ring_mul (product_ring (:E) (\e. r)) f g =
               (\e. ring_mul r (f e) (g e))) /\
        (!f g. ring_add (product_ring (:E) (\e. r)) f g =
               (\e. ring_add r (f e) (g e)))`,
  REWRITE_TAC[PRODUCT_RING; RESTRICTION_UNIV]);;

let RH_RESONANCE_PROD_SUM = prove
 (`!(r:R ring) (t:K->bool) (f:K->E->R).
        FINITE t /\ (!a e. a IN t ==> f a e IN ring_carrier r)
        ==> ring_sum (product_ring (:E) (\e. r)) t f =
            (\e. ring_sum r t (\a. f a e))`,
  ASM_SIMP_TAC[RING_SUM_PRODUCT_RING; RH_RESONANCE_PROD_CARRIER; RESTRICTION_UNIV]);;

let RH_RESONANCE_PERM_ENTRY_CARRIER = prove
 (`!(r:R ring) (pm:E->num->num) i j.
        rh_resonance_perm_entry r pm i j IN
        ring_carrier(product_ring (:E) (\e. r))`,
  ASM_SMT_TAC[RH_RESONANCE_PROD_CARRIER; rh_resonance_perm_entry; RING_0; RING_1]);;

let RH_RESONANCE_PERM_ENTRY_IN = prove
 (`!(r:R ring) (pm:E->num->num) i j e.
        rh_resonance_perm_entry r pm i j e IN ring_carrier r`,
  MESON_TAC[RH_RESONANCE_PERM_ENTRY_CARRIER; RH_RESONANCE_PROD_CARRIER]);;

let RH_RESONANCE_ROW_SUM = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) q i.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!e. q e permutes {j | j < n}) /\ i < n
        ==> ring_sum s {j | j < n} (\j. ph (rh_resonance_perm_entry r q i j)) =
            ring_1 s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_resonance_perm_entry (r:R ring) (q:E->num->num) i`; `{j:num | j < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism(product_ring (:E) (\e. (r:R ring)),(s:S ring))
                       (ph:(E->R)->S)`))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; RH_RESONANCE_PERM_ENTRY_CARRIER; o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:R ring`; `{j:num | j < n}`;
                 `rh_resonance_perm_entry (r:R ring) (q:E->num->num) i`]
    RH_RESONANCE_PROD_SUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RH_RESONANCE_PERM_ENTRY_IN; RH_RESONANCE_SUM_PERM_ENTRY;
    GSYM RH_RESONANCE_PROD_OPS] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]));;

let RH_RESONANCE_ROW_MUL = prove
 (`!(r:R ring) (s:S ring) (ph:(E->R)->S) q i j l.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph
        ==> ring_mul s (ph (rh_resonance_perm_entry r q i j))
                       (ph (rh_resonance_perm_entry r q i l)) =
            if j = l then ph (rh_resonance_perm_entry r q i j) else ring_0 s`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(ph:(E->R)->S) (ring_mul (product_ring (:E) (\e. (r:R ring)))
                      (rh_resonance_perm_entry r (q:E->num->num) i j)
                      (rh_resonance_perm_entry r q i l))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RH_RESONANCE_PERM_ENTRY_CARRIER];
    REWRITE_TAC[RH_RESONANCE_PROD_OPS; RH_RESONANCE_PERM_ENTRY_MUL] THEN
    ASM_SMT_TAC[RH_RESONANCE_PROD_OPS; RING_HOMOMORPHISM_0]]);;

let RH_RESONANCE_COL_ORTH = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) q k l.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!e. q e permutes {j | j < n}) /\ k < n /\ l < n
        ==> ring_sum s {j | j < n}
              (\j. ring_mul s (ph (rh_resonance_perm_entry r q j k))
                              (ph (rh_resonance_perm_entry r q j l))) =
            if k = l then ring_1 s else ring_0 s`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s {j | j < n}
      (\j. (ph:(E->R)->S) (ring_mul (product_ring (:E) (\e. (r:R ring)))
                 (rh_resonance_perm_entry r (q:E->num->num) j k)
                 (rh_resonance_perm_entry r q j l)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RH_RESONANCE_PERM_ENTRY_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j. ring_mul (product_ring (:E) (\e. (r:R ring)))
           (rh_resonance_perm_entry r (q:E->num->num) j k)
           (rh_resonance_perm_entry r q j l)`; `{j:num | j < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism(product_ring (:E) (\e. (r:R ring)),(s:S ring))
                       (ph:(E->R)->S)`))) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_MUL; RH_RESONANCE_PERM_ENTRY_CARRIER];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[RH_RESONANCE_PROD_OPS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_RESONANCE_PROD_SUM o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_NUMSEG_LT; RING_MUL; RH_RESONANCE_PERM_ENTRY_IN];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(\e. ring_sum (r:R ring) {j | j < n}
          (\a. ring_mul r (rh_resonance_perm_entry r (q:E->num->num) a k e)
                          (rh_resonance_perm_entry r q a l e))) =
    (\e:E. if k = l then ring_1 r else ring_0 r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `e:E` THEN
    MP_TAC(SPECL [`q:E->num->num`; `n:num`; `e:E`; `k:num`]
      RH_RESONANCE_INVERSE_IN) THEN
    MP_TAC(SPECL [`q:E->num->num`; `n:num`; `e:E`; `l:num`]
      RH_RESONANCE_INVERSE_IN) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (r:R ring) {j | j < n}
        (\j. if j = (q:E->num->num) e k
             then (if k = l then ring_1 r else ring_0 r) else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[rh_resonance_perm_entry] THEN
      ASM_SMT_TAC[PERMUTES_INVERSE_EQ; RING_MUL_LID; RING_MUL_LZERO;
        RING_0; RING_1];
      ASM_CASES_TAC `k:num = l` THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_1; COND_ID]];
    ASM_SMT_TAC[RH_RESONANCE_PROD_OPS; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]]);;

let RH_RESONANCE_OVER_CARRIER = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) q x.
        rh_resonance_scramble_over r s n ph q x IN
        ring_carrier(product_ring {i | i < n} (\i. s))`,
  SIMP_TAC[rh_resonance_scramble_over; PRODUCT_RING; cartesian_product; IN_ELIM_THM;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION; RING_SUM]);;

let RH_RESONANCE_MAT_IN = prove
 (`!(r:R ring) (s:S ring) (ph:(E->R)->S) q i j.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph
        ==> ph (rh_resonance_perm_entry r q i j) IN ring_carrier s`,
  SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RH_RESONANCE_PERM_ENTRY_CARRIER]);;

let RH_RESONANCE_MULSUM = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) q i x y.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!j. j < n ==> x j IN ring_carrier s /\ y j IN ring_carrier s)
        ==> ring_mul s
              (ring_sum s {j | j < n}
                 (\j. ring_mul s (ph (rh_resonance_perm_entry r q i j)) (x j)))
              (ring_sum s {j | j < n}
                 (\l. ring_mul s (ph (rh_resonance_perm_entry r q i l)) (y l))) =
            ring_sum s {j | j < n}
              (\j. ring_mul s (ph (rh_resonance_perm_entry r q i j))
                              (ring_mul s (x j) (y j)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `M = \j. (ph:(E->R)->S) (rh_resonance_perm_entry r q i j)` THEN
  SUBGOAL_THEN `!j. (M:num->S) j IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_SIMP_TAC[RH_RESONANCE_MAT_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (ph:(E->R)->S) (rh_resonance_perm_entry (r:R ring) (q:E->num->num) i j) =
        (M:num->S) j`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUM; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s {l | l < n}
      (\l. if l = j then ring_mul s ((M:num->S) j)
                           (ring_mul s ((x:num->S) j) ((y:num->S) j))
           else ring_0 s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul s (ring_mul s ((M:num->S) j) (M l))
                 (ring_mul s ((x:num->S) j) ((y:num->S) l))` THEN
    CONJ_TAC THENL
     [RING_TAC THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL; RH_RESONANCE_ROW_MUL]];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL]]);;

let RH_RESONANCE_OVER_HOM = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) q.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!e. q e permutes {j | j < n})
        ==> ring_homomorphism(product_ring {i | i < n} (\i. s),
                              product_ring {i | i < n} (\i. s))
                             (rh_resonance_scramble_over r s n ph q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    RH_RESONANCE_OVER_CARRIER; PRODUCT_RING; cartesian_product; IN_ELIM_THM;
    rh_resonance_scramble_over; RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {j | j < n}
        (\j. (ph:(E->R)->S) (rh_resonance_perm_entry (r:R ring) q i j))` THEN
    ASM_SMT_TAC[RING_SUM_EQ; RESTRICTION; RING_MUL_RID; RH_RESONANCE_MAT_IN;
      RH_RESONANCE_ROW_SUM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s {j | j < n}
        (\j. ring_add s
               (ring_mul s ((ph:(E->R)->S)
                              (rh_resonance_perm_entry (r:R ring) q i j))
                           ((x:num->S) j))
               (ring_mul s (ph (rh_resonance_perm_entry r q i j))
                           ((y:num->S) j)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_ADD_LDISTRIB; RH_RESONANCE_MAT_IN];
      ASM_SIMP_TAC[RING_SUM_ADD; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL;
        RH_RESONANCE_MAT_IN]];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RH_RESONANCE_MULSUM] THEN
    ASM_SMT_TAC[RING_SUM_EQ]]);;

let RH_RESONANCE_OVER_LEFT_INV = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) q x.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!e. q e permutes {j | j < n}) /\
        x IN ring_carrier(product_ring {i | i < n} (\i. s))
        ==> rh_resonance_scramble_over r s n ph (\e. inverse (q e))
              (rh_resonance_scramble_over r s n ph q x) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `RESTRICTION {i | i < n} (x:num->S) = x`
   (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THENL
   [ASM_REWRITE_TAC[RESTRICTION_FIXPOINT; IN]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [rh_resonance_scramble_over] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `n:num`; `q:E->num->num`]
    RH_RESONANCE_PERM_ENTRY_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s {j | j < n}
      (\j. ring_sum s {l | l < n}
             (\l. ring_mul s ((ph:(E->R)->S)
                                (rh_resonance_perm_entry (r:R ring) q j k))
                    (ring_mul s (ph (rh_resonance_perm_entry r q j l))
                                ((x:num->S) l))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM;
      RH_RESONANCE_SCRAMBLE_OVER_APPLY; RING_SUM_LMUL; FINITE_NUMSEG_LT; RING_MUL;
      RH_RESONANCE_MAT_IN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RH_RESONANCE_MAT_IN];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s {l | l < n} (\l. if l = k then (x:num->S) k else ring_0 s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul s (ring_sum s {j | j < n}
                   (\j. ring_mul s ((ph:(E->R)->S)
                                      (rh_resonance_perm_entry (r:R ring) q j k))
                                   (ph (rh_resonance_perm_entry r q j l))))
                 ((x:num->S) l)` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL;
                     RH_RESONANCE_MAT_IN];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_ASSOC; RH_RESONANCE_MAT_IN];
      ASM_SMT_TAC[RH_RESONANCE_COL_ORTH; RING_MUL_LID; RING_MUL_LZERO]];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]]);;

let RH_RESONANCE_SCRAMBLE_OVER_INV = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) pm.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!e. pm e permutes {j | j < n})
        ==> ring_isomorphisms(product_ring {i | i < n} (\i. s),
                              product_ring {i | i < n} (\i. s))
              (rh_resonance_scramble_over r s n ph pm,
               rh_resonance_scramble_over r s n ph (\e. inverse (pm e)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\e. inverse (inverse ((pm:E->num->num) e))) = pm`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[PERMUTES_INVERSE_INVERSE];
    ALL_TAC] THEN
  REWRITE_TAC[ring_isomorphisms] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_OVER_HOM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RH_RESONANCE_OVER_HOM THEN ASM_SIMP_TAC[PERMUTES_INVERSE];
    ASM_SIMP_TAC[RH_RESONANCE_OVER_LEFT_INV];
    ASM_SMT_TAC[RH_RESONANCE_OVER_LEFT_INV; PERMUTES_INVERSE]]);;

let RH_RESONANCE_MAP_SCRAMBLE = prove
 (`!(r:R ring) (s:S ring) n (ph:(E->R)->S) pm x.
        ring_homomorphism(product_ring (:E) (\e. r),s) ph /\
        (!e. pm e permutes {j | j < n}) /\
        (!j e. j < n ==> x j e IN ring_carrier r)
        ==> RESTRICTION {i | i < n} (\i. ph (rh_resonance_scramble pm x i)) =
            rh_resonance_scramble_over r s n ph pm
              (RESTRICTION {i | i < n} (\i. ph (x i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_scramble_over; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_SCRAMBLE_APPLY_EQ_SUM] THEN
  SUBGOAL_THEN
   `(\e. ring_sum r {j | j < n}
           (\j. ring_mul r (rh_resonance_perm_entry r pm i j e)
                           ((x:num->E->R) j e))) =
    ring_sum (product_ring (:E) (\e. r)) {j | j < n}
      (\j. ring_mul (product_ring (:E) (\e. r))
             (rh_resonance_perm_entry r (pm:E->num->num) i j) (x j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RH_RESONANCE_PROD_OPS] THEN ASM_SMT_TAC[RH_RESONANCE_PROD_SUM;
     FINITE_NUMSEG_LT; RING_MUL; RH_RESONANCE_PERM_ENTRY_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j. ring_mul (product_ring (:E) (\e. (r:R ring)))
           (rh_resonance_perm_entry r (pm:E->num->num) i j) ((x:num->E->R) j)`;
    `{j:num | j < n}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism(product_ring (:E) (\e. (r:R ring)),(s:S ring))
                       (ph:(E->R)->S)`))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL;
      RH_RESONANCE_PERM_ENTRY_CARRIER; RH_RESONANCE_PROD_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  ASM_SIMP_TAC[RH_RESONANCE_PERM_ENTRY_CARRIER; RH_RESONANCE_PROD_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Lead and full components of a paired pulse vector.                        *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_lead = new_definition
 `rh_resonance_lead (x:num->E->R#R) = \i e. FST (x i e)`;;

let rh_resonance_full = new_definition
 `rh_resonance_full (x:num->E->R#R) = \i e. SND (x i e)`;;

let RH_RESONANCE_LEAD_APPLY = prove
 (`!(x:num->E->R#R) i e. rh_resonance_lead x i e = FST (x i e)`,
  REWRITE_TAC[rh_resonance_lead]);;

let RH_RESONANCE_FULL_APPLY = prove
 (`!(x:num->E->R#R) i e. rh_resonance_full x i e = SND (x i e)`,
  REWRITE_TAC[rh_resonance_full]);;

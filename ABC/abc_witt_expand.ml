(* ========================================================================= *)
(* Substituting Witt ring polynomials (paragraph 2 of the paper): weighted   *)
(* degree bounds for the slot expansion abc_witt_expand_w of a polynomial    *)
(* with Witt vector coefficients, the energy bound in characteristic p, the  *)
(* starting energy bound, and the increment bound for the translate of the   *)
(* slot expansion (ABC_WITT_W_LOW_EXPAND_W_SHIFT_SUB).                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_bounds.ml. A polynomial f with Witt vector    *)
(*   coefficients is an element of poly_ring (abc_witt_w p s r) (:V); a      *)
(*   degree bound for it is abc_witt_deg (abc_witt_w p s r) w d f; its value *)
(*   at z is poly_extend (abc_witt_w p s r,abc_witt_w p s r) I z f.          *)
(* - The translation by z of the slot expansion of f is                      *)
(*   abc_witt_shift p s r z o abc_witt_expand_w p s r f; the Witt difference *)
(*   is ring_sub of abc_witt_w p s (poly_ring r (:V#num)).                   *)
(* - ABC_WITT_DEG_TO_ENERGY assumes ~(s = 0) and f in abc_witt_wp r s, and   *)
(*   nothing on p.                                                           *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_WITT_HOM_EXPAND_GEN = prove
 (`!(r:A ring) (k:B ring) g (f:(V->num)->A).
        ring_homomorphism(poly_ring r (:V),k) g /\ ring_polynomial r f
        ==> g f =
            ring_sum k {m | ~(f m = ring_0 r)}
              (\m. ring_mul k (g (poly_const r (f m)))
                     (ring_product k (monomial_vars m)
                        (\i. ring_pow k (g (poly_var r i)) (m i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `(:V)`;
                 `(g:((V->num)->A)->B) o poly_const r`;
                 `(g:((V->num)->A)->B) o poly_var r`;
                 `g:((V->num)->A)->B`; `f:(V->num)->A`]
    POLY_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[poly_extend; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Weight and energy.                                                        *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_EXPAND_W_SCALED = prove
 (`!p s (r:A ring) (w:V->real) d f.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V)) /\
        abc_witt_deg (abc_witt_w p s r) w d f
        ==> abc_witt_w_deg p s r (abc_witt_scaled_wt p w) d
                           (abc_witt_expand_w p s r f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial (abc_witt_w p s (r:A ring))
                  (f:(V->num)->num->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[POLY_RING_IMP_POLYNOMIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`abc_witt_w p s (r:A ring)`;
                 `abc_witt_w p s (poly_ring (r:A ring) (:V#num))`;
                 `abc_witt_expand_w p s (r:A ring):
                    ((V->num)->num->A)->num->(V#num->num)->A`;
                 `f:(V->num)->num->A`] ABC_WITT_HOM_EXPAND_GEN) THEN
  ASM_SIMP_TAC[ABC_WITT_RING_HOMOMORPHISM_EXPAND_W] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_DEG_SUM THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_polynomial (abc_witt_w p s (r:A ring))
                   (f:(V->num)->num->A)` THEN SIMP_TAC[ring_polynomial];
    ALL_TAC] THEN
  X_GEN_TAC `m:V->num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:(V->num)->num->A) m IN ring_carrier(abc_witt_w p s r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(monomial_vars(m:V->num))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_EXPAND_W_C; ABC_WITT_EXPAND_W_X] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; ABC_WITT_W_CONST_IN_CARRIER; RING_PRODUCT];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_W_DEG_MONO THEN
  EXISTS_TAC `&0 + abc_witt_weight (w:V->real) m` THEN ASM_SMT_TAC[ABC_WITT_W_DEG_MUL;
    ABC_WITT_W_CONST_IN_CARRIER; RING_PRODUCT; ABC_WITT_W_DEG_MAP_C; abc_witt_weight;
    ABC_WITT_W_DEG_PROD; RING_POW; ABC_WITT_WX_IN_CARRIER; ABC_WITT_W_DEG_POW;
    ABC_WITT_W_DEG_WX_SCALED; abc_witt_deg; abc_witt_on_supp]);;

let ABC_WITT_DEG_EXPAND_W = prove
 (`!p s (r:A ring) d (f:(V->num)->num->A).
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V)) /\
        abc_witt_deg (abc_witt_w p s r) (\i. &1) d f
        ==> abc_witt_w_deg p s r (abc_witt_wt p) d (abc_witt_expand_w p s r f)`,
  SIMP_TAC[ABC_WITT_WT_AS_SCALED; ABC_WITT_DEG_EXPAND_W_SCALED]);;

let ABC_WITT_W_ENERGY_EXPAND_W = prove
 (`!p s (r:A ring) (f:(V->num)->num->A).
        prime p /\ ~(p = 2) /\ ring_char r = p /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V))
        ==> abc_witt_w_energy p s r (abc_witt_energy p)
                              (abc_witt_expand_w p s r f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring (abc_witt_w p s r) (:V))
        ==> abc_witt_w_energy p s r (abc_witt_energy p)
              (abc_witt_expand_w p s r (g:(V->num)->num->A))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  ASM_SMT_TAC[ABC_WITT_EXPAND_W_C; ABC_WITT_EXPAND_W_X; ABC_WITT_W_ENERGY_MAP_C;
    ABC_WITT_W_ENERGY_WX; ABC_WITT_RING_HOMOMORPHISM_EXPAND_W; RING_HOMOMORPHISM_ADD;
    ABC_WITT_W_ENERGY_ADD; ABC_WITT_EXPAND_W_IN_CARRIER; RING_HOMOMORPHISM_MUL;
    ABC_WITT_W_ENERGY_MUL]);;
let ABC_WITT_DEG_TO_ENERGY = prove
 (`!p s (r:A ring) d (f:(V#num->num)->A).
        ~(s = 0) /\ f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_energy p) ((&s - &1) * d) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; poly_vars; UNIONS_SUBSET;
    FORALL_IN_GSPEC; abc_witt_deg; abc_witt_on_supp] THEN STRIP_TAC THEN
  X_GEN_TAC `m:V#num->num` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(&s - &1) * abc_witt_weight (abc_witt_wt p) (m:V#num->num)` THEN
  ASM_SMT_TAC[abc_witt_weight; SUM_LMUL; SUM_LE; abc_witt_energy; abc_witt_wt; REAL_MUL_AC;
    REAL_POW_LE; REAL_LE_LMUL; ring_polynomial; ring_powerseries; INFINITE]);;

let ABC_WITT_SHIFT_O_IN_CARRIER = prove
 (`!p s (r:A ring) (z:V->num->A) y.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        y IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))
        ==> abc_witt_shift p s r z o y IN
            ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))`,
  ASM_SMT_TAC[ABC_WITT_W_MAP_IN_CARRIER; ABC_WITT_SHIFT_HOM_FULL]);;

let ABC_WITT_W_LOW_WT_IDEAL = prove
 (`!p s (r:A ring) x y.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        y IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1) y
        ==> abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (ring_mul (abc_witt_w p s (poly_ring r (:V#num))) x y) /\
            abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (ring_mul (abc_witt_w p s (poly_ring r (:V#num))) y x)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `abc_witt_wt p:V#num->real`;
                   `&0`; `&1`; `x:num->(V#num->num)->A`;
                   `y:num->(V#num->num)->A`] ABC_WITT_W_LOW_MUL) THEN
    REWRITE_TAC[REAL_ADD_LID];
    MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `abc_witt_wt p:V#num->real`;
                   `&1`; `&0`; `y:num->(V#num->num)->A`;
                   `x:num->(V#num->num)->A`] ABC_WITT_W_LOW_MUL) THEN
    REWRITE_TAC[REAL_ADD_RID]] THEN
  ASM_SIMP_TAC[ABC_WITT_W_LOW_ANY; ABC_WITT_WT_NONNEG]);;

let ABC_WITT_W_LOW_SUB_ADD = prove
 (`!p s (r:A ring) a1 a2 b1 b2.
        prime p /\ ~(p = 2) /\
        a1 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        a2 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        b1 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        b2 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1) (ring_sub (abc_witt_w p s (poly_ring r (:V#num))) a1 b1) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1) (ring_sub (abc_witt_w p s (poly_ring r (:V#num))) a2 b2)
        ==> abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (ring_sub (abc_witt_w p s (poly_ring r (:V#num))) (ring_add (abc_witt_w p s (poly_ring r (:V#num))) a1 a2) (ring_add (abc_witt_w p s (poly_ring r (:V#num))) b1 b2))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (RING_RULE
   `ring_sub r (ring_add r a1 a2) (ring_add r b1 b2) =
    ring_add r (ring_sub r a1 b1) (ring_sub r a2 b2):A`) o rand o snd) THEN
  ASM_SMT_TAC[ABC_WITT_W_LOW_ADD; RING_SUB]);;

let ABC_WITT_W_LOW_SUB_MUL = prove
 (`!p s (r:A ring) a1 a2 b1 b2.
        prime p /\ ~(p = 2) /\
        a1 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        a2 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        b1 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        b2 IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1) (ring_sub (abc_witt_w p s (poly_ring r (:V#num))) a1 b1) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1) (ring_sub (abc_witt_w p s (poly_ring r (:V#num))) a2 b2)
        ==> abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (ring_sub (abc_witt_w p s (poly_ring r (:V#num))) (ring_mul (abc_witt_w p s (poly_ring r (:V#num))) a1 a2) (ring_mul (abc_witt_w p s (poly_ring r (:V#num))) b1 b2))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (RING_RULE
   `ring_sub r (ring_mul r a1 a2) (ring_mul r b1 b2) =
    ring_add r (ring_mul r a1 (ring_sub r a2 b2))
               (ring_mul r (ring_sub r a1 b1) b2):A`) o rand o snd) THEN
  ASM_SMT_TAC[ABC_WITT_W_LOW_ADD; RING_SUB; RING_MUL; ABC_WITT_W_LOW_WT_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* Increments and pullback.                                                  *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_LOW_EXPAND_W_SHIFT_SUB = prove
 (`!p s (r:A ring) (f:(V->num)->num->A) z.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V)) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r))
        ==> abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (ring_sub (abc_witt_w p s (poly_ring r (:V#num)))
                 (abc_witt_shift p s r z o abc_witt_expand_w p s r f)
                 (poly_const r o
                  poly_extend (abc_witt_w p s r,abc_witt_w p s r) I z f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (abc_witt_w p s r) (:V),
                      abc_witt_w p s (poly_ring r (:V#num)))
      (\g. abc_witt_shift p s r (z:V->num->A) o abc_witt_expand_w p s r g)`
  (LABEL_TAC "A") THENL
   [SUBGOAL_THEN
     `(\g. abc_witt_shift p s r (z:V->num->A) o abc_witt_expand_w p s r g) =
      (\q. abc_witt_shift p s r z o q) o abc_witt_expand_w p s r`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `abc_witt_w p s (poly_ring (r:A ring) (:V#num))` THEN
    ASM_SIMP_TAC[ABC_WITT_RING_HOMOMORPHISM_EXPAND_W; ABC_WITT_W_MAP; ABC_WITT_SHIFT_HOM_FULL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (abc_witt_w p s r) (:V),
                      abc_witt_w p s (poly_ring r (:V#num)))
      (\g. poly_const r o
           poly_extend (abc_witt_w p s r,abc_witt_w p s r) I (z:V->num->A) g)`
  (LABEL_TAC "B") THENL
   [SUBGOAL_THEN
     `(\g. poly_const r o
           poly_extend (abc_witt_w p s r,abc_witt_w p s r) I (z:V->num->A) g) =
      (\a:num->A. (poly_const r:A->(V#num->num)->A) o a) o
      poly_extend (abc_witt_w p s r,abc_witt_w p s r) I z`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `abc_witt_w p s (r:A ring)` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND;
      RING_HOMOMORPHISM_I; ABC_WITT_W_MAP; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(poly_ring (abc_witt_w p s r) (:V))
        ==> abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (ring_sub (abc_witt_w p s (poly_ring r (:V#num)))
                 (abc_witt_shift p s r (z:V->num->A) o
                  abc_witt_expand_w p s r g)
                 (poly_const r o
                  poly_extend (abc_witt_w p s r,abc_witt_w p s r) I z g))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_WITT_EXPAND_W_C; POLY_EXTEND_CONST; RING_HOMOMORPHISM_I;
                 I_THM] THEN
    SUBGOAL_THEN
     `abc_witt_shift p s r (z:V->num->A) o
      ((poly_const r:A->(V#num->num)->A) o (c:num->A)) = poly_const r o c`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[FUN_EQ_THM; o_THM; ABC_WITT_SHIFT_C; ABC_WITT_W_SLOT_IN_CARRIER];
      ASM_SIMP_TAC[RING_SUB_REFL; ABC_WITT_W_CONST_IN_CARRIER;
                   ABC_WITT_W_LOW_ZERO]];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_WITT_EXPAND_W_X; POLY_EXTEND_VAR; RING_HOMOMORPHISM_I;
                 ABC_WITT_MAP_SHIFT_WX] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (RING_RULE `ring_sub r (ring_add r x y) x = y:A`) o rand o snd) THEN
    ASM_SIMP_TAC[ABC_WITT_W_CONST_IN_CARRIER; ABC_WITT_WX_IN_CARRIER;
      ABC_WITT_W_LOW_WX];
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; ABC_WITT_W_LOW_SUB_ADD; ABC_WITT_SHIFT_O_IN_CARRIER;
      ABC_WITT_EXPAND_W_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER; POLY_EXTEND];
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ABC_WITT_W_LOW_SUB_MUL; ABC_WITT_SHIFT_O_IN_CARRIER;
      ABC_WITT_EXPAND_W_IN_CARRIER; ABC_WITT_W_CONST_IN_CARRIER; POLY_EXTEND]]);;
let ABC_WITT_W_LOW_EXPAND_W_SHIFT = prove
 (`!p s (r:A ring) (f:(V->num)->num->A) z.
        prime p /\ ~(p = 2) /\
        f IN ring_carrier(poly_ring (abc_witt_w p s r) (:V)) /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        poly_extend (abc_witt_w p s r,abc_witt_w p s r) I z f =
        ring_0(abc_witt_w p s r)
        ==> abc_witt_w_low p s r (abc_witt_wt p) (&1)
              (abc_witt_shift p s r z o abc_witt_expand_w p s r f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_LOW_EXPAND_W_SHIFT_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `poly_ring (r:A ring) (:V#num)`;
                 `poly_const (r:A ring):A->(V#num->num)->A`] ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_0; RING_SUB_RZERO;
    ABC_WITT_SHIFT_O_IN_CARRIER; ABC_WITT_EXPAND_W_IN_CARRIER]);;

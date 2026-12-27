(* ========================================================================= *)
(* Substitution bounds: the calculus of the degree predicates                *)
(* abc_witt_w_deg, abc_witt_w_low, abc_witt_w_homog and abc_witt_w_energy    *)
(* combined with substitution by abc_witt_waeval, the bounds for the Witt    *)
(* variables abc_witt_wx, and ABC_WITT_DEG_SHIFT for translation by a fixed  *)
(* tuple of Witt vectors.                                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_energy.ml and ABC/abc_witt_defs.ml. A tuple   *)
(*   of Witt vectors of polynomials is x:V->num->(W->num)->B with slots in   *)
(*   poly_ring k (:W); for a ring homomorphism h from r to k the             *)
(*   substitution of x in f is                                               *)
(*   abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f.            *)
(* - The substitution bounds do not use the Witt ring and need no hypothesis *)
(*   on p; they assume f IN ring_carrier(abc_witt_wp r s), and their slot    *)
(*   conditions are for j < s.                                               *)
(* - ABC_WITT_ONE_LE_WT assumes prime p; the translation bound assumes       *)
(*   prime p /\ ~(p = 2).                                                    *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_energy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The weights.                                                              *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_WT_NONNEG = prove
 (`!p (v:V#num). &0 <= abc_witt_wt p v`,
  SIMP_TAC[abc_witt_wt; REAL_POW_LE; REAL_POS]);;

let ABC_WITT_ONE_LE_WT = prove
 (`!p (v:V#num). prime p ==> &1 <= abc_witt_wt p v`,
  ASM_SMT_TAC[abc_witt_wt; REAL_POW_LE_1; PRIME_GE_2]);;

let ABC_WITT_WT_AS_SCALED = prove
 (`!p. abc_witt_wt p:V#num->real = abc_witt_scaled_wt p (\i. &1)`,
  REWRITE_TAC[FUN_EQ_THM; abc_witt_scaled_wt; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Variable and substitution rules.                                          *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_DEG_WX_SCALED = prove
 (`!p s (r:A ring) (v:V->real) i.
        abc_witt_w_deg p s r (abc_witt_scaled_wt p v) (v i) (abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_deg; abc_witt_wx; ABC_WITT_DEG_X; abc_witt_scaled_wt; abc_witt_wt]);;
let ABC_WITT_W_DEG_WX = prove
 (`!p s (r:A ring) (i:V).
        abc_witt_w_deg p s r (abc_witt_wt p) (&1) (abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_deg; abc_witt_wx; ABC_WITT_DEG_X; abc_witt_wt]);;
let ABC_WITT_WAEVAL_RESTRICT = prove
 (`!(r:A ring) (a:B ring) h (x:V->num->B) s f.
        (!i j. x i j IN ring_carrier a) /\ f IN ring_carrier(abc_witt_wp r s)
        ==> abc_witt_waeval (r,a) h x f =
            poly_extend (r,a) h
              (\v. if SND v < s then x (FST v) (SND v) else ring_0 a) f`,
  ASM_SMT_TAC[abc_witt_waeval; abc_witt_wp; POLY_EXTEND_EQ]);;

let ABC_WITT_DEG_WAEVAL = prove
 (`!s (r:A ring) (k:B ring) h (v':V#num->real) (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_deg r v' d f /\ (!i j. j < s ==> abc_witt_deg k w (v' (i,j)) (x i j))
        ==> abc_witt_deg k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_RESTRICT] THEN
  MATCH_MP_TAC ABC_WITT_DEG_AEVAL THEN EXISTS_TAC `v':V#num->real` THEN
  ASM_SMT_TAC[RING_0; POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO; ABC_WITT_WP_RING_POLYNOMIAL]);;
let ABC_WITT_DEG_WAEVAL_SCALED = prove
 (`!p s (r:A ring) (k:B ring) h (v:V->real) (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_deg r (abc_witt_scaled_wt p v) d f /\ (!i. abc_witt_w_deg p s k w (v i) (x i))
        ==> abc_witt_deg k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_DEG_WAEVAL; abc_witt_scaled_wt; abc_witt_wt; abc_witt_w_deg]);;
let ABC_WITT_DEG_WAEVAL_WT = prove
 (`!p s (r:A ring) (k:B ring) h (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_deg r (abc_witt_wt p) d f /\ (!i. abc_witt_w_deg p s k w (&1) (x i))
        ==> abc_witt_deg k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_DEG_WAEVAL; abc_witt_wt; abc_witt_w_deg]);;

let ABC_WITT_W_LOW_WX = prove
 (`!p s (r:A ring) (i:V).
        abc_witt_w_low p s r (abc_witt_wt p) (&1) (abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_low; abc_witt_wx; ABC_WITT_LOW_X; abc_witt_wt]);;
let ABC_WITT_LOW_WAEVAL = prove
 (`!s (r:A ring) (k:B ring) h (v':V#num->real) (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_low r v' d f /\ (!i j. j < s ==> abc_witt_low k w (v' (i,j)) (x i j))
        ==> abc_witt_low k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  REWRITE_TAC[ABC_WITT_LOW_IFF_DEG_NEG; ABC_WITT_DEG_WAEVAL]);;
let ABC_WITT_LOW_WAEVAL_SCALED = prove
 (`!p s (r:A ring) (k:B ring) h (v:V->real) (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_low r (abc_witt_scaled_wt p v) d f /\ (!i. abc_witt_w_low p s k w (v i) (x i))
        ==> abc_witt_low k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_LOW_WAEVAL; abc_witt_scaled_wt; abc_witt_wt; abc_witt_w_low]);;

let ABC_WITT_W_HOMOG_WX = prove
 (`!p s (r:A ring) (i:V).
        abc_witt_w_homog p s r (abc_witt_wt p) (&1) (abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_homog; abc_witt_wx; ABC_WITT_HOMOG_X; abc_witt_wt]);;
let ABC_WITT_HOMOG_WAEVAL = prove
 (`!s (r:A ring) (k:B ring) h (v':V#num->real) (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_homog r v' d f /\ (!i j. j < s ==> abc_witt_homog k w (v' (i,j)) (x i j))
        ==> abc_witt_homog k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_WAEVAL_RESTRICT] THEN
  MATCH_MP_TAC ABC_WITT_HOMOG_AEVAL THEN EXISTS_TAC `v':V#num->real` THEN
  ASM_SMT_TAC[RING_0; POLY_RING_CLAUSES; ABC_WITT_HOMOG_ZERO; ABC_WITT_WP_RING_POLYNOMIAL]);;

let ABC_WITT_HOMOG_WAEVAL_WT = prove
 (`!p s (r:A ring) (k:B ring) h (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_homog r (abc_witt_wt p) d f /\ (!i. abc_witt_w_homog p s k w (&1) (x i))
        ==> abc_witt_homog k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_HOMOG_WAEVAL; abc_witt_wt; abc_witt_w_homog]);;
let ABC_WITT_W_ENERGY_WX = prove
 (`!p s (r:A ring) (i:V).
        abc_witt_w_energy p s r (abc_witt_energy p) (abc_witt_wx r s i)`,
  ASM_SMT_TAC[abc_witt_w_energy; abc_witt_wx; ABC_WITT_DEG_X; abc_witt_energy; abc_witt_wt]);;
let ABC_WITT_DEG_WAEVAL_ENERGY = prove
 (`!p s (r:A ring) (k:B ring) h (w:W->real) d f (x:V->num->(W->num)->B).
        ring_homomorphism(r,k) h /\ f IN ring_carrier(abc_witt_wp r s) /\
        (!i j. x i j IN ring_carrier(poly_ring k (:W))) /\
        abc_witt_deg r (abc_witt_energy p) d f /\ (!i. abc_witt_w_energy p s k w (x i))
        ==> abc_witt_deg k w d (abc_witt_waeval (r,poly_ring k (:W)) (poly_const k o h) x f)`,
  ASM_SMT_TAC[ABC_WITT_DEG_WAEVAL; abc_witt_energy; abc_witt_wt; abc_witt_w_energy]);;

(* ------------------------------------------------------------------------- *)
(* Translations.                                                             *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_DEG_SHIFT = prove
 (`!p s (r:A ring) d (z:V->num->A) f.
        prime p /\ ~(p = 2) /\ (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_deg r (abc_witt_wt p) d f
        ==> abc_witt_deg r (abc_witt_wt p) d (abc_witt_shift p s r z f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_shift] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `r:A ring`; `I:A->A`;
                 `abc_witt_wt p:V#num->real`; `d:real`; `f:(V#num->num)->A`;
                 `\i:V. ring_add (abc_witt_w p s (poly_ring (r:A ring) (:V#num)))
                          (poly_const r o (z:V->num->A) i) (abc_witt_wx r s i)`] ABC_WITT_DEG_WAEVAL_WT) THEN
  REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_I] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; ABC_WITT_SHIFT_VEC];
    X_GEN_TAC `i:V`] THEN
  MATCH_MP_TAC ABC_WITT_W_DEG_ADD THEN
  ASM_SIMP_TAC[ABC_WITT_W_CONST_IN_CARRIER; ABC_WITT_WX_IN_CARRIER;
               ABC_WITT_W_DEG_WX] THEN
  ASM_SMT_TAC[ABC_WITT_W_DEG_MONO; ABC_WITT_W_DEG_MAP_C]);;

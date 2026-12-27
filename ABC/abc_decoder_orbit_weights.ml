(* ========================================================================= *)
(* Weight estimates for the normal form (paper, section 6, "Normal form").   *)
(* The entries are Witt vectors over a polynomial ring in auxiliary          *)
(* variables of assigned real weights. Upper bounds (Carnot degree, by the   *)
(* step: abc_decoder_normal_form_has_degree) and lower bounds (small weight, *)
(* independent of the step: abc_decoder_normal_form_is_small) are preserved  *)
(* by the normal form N; the lower bounds are preserved even by conjugation  *)
(* with arbitrary matrices for nonnegative weights.                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_orbit_normal.ml and ABC/abc_witt_ops.ml:   *)
(*   the polynomial ring is poly_ring r (:X) over all variables of the type  *)
(*   X (convention of ABC/abc_witt_defs.ml), the Witt ring of it is          *)
(*   abc_witt_w p s (poly_ring r (:X)), the group over that is               *)
(*   abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))), and N is           *)
(*   abc_decoder_normal_form_n p s (poly_ring r (:X)). The upper and lower   *)
(*   bounds for Witt vectors are abc_witt_w_deg p s r and abc_witt_w_low p s *)
(*   r, those for polynomials abc_witt_deg r and abc_witt_low r (r the       *)
(*   coefficient ring of the polynomials).                                   *)
(* - abc_decoder_normal_form_has_degree p s r w g and                        *)
(*   abc_decoder_normal_form_is_small p s r w g are conditions at the roots. *)
(* - As everywhere for the Witt ring, the statements using its ring          *)
(*   structure assume prime p /\ ~(p = 2) (ABC/abc_witt_vec.ml); matrices    *)
(*   are in the group carrier and Witt vectors in the Witt ring carrier;     *)
(*   slots v are in abc_decoder_slot s, i < s.                               *)
(* - ABC_DECODER_NORMAL_FORM_DEGREE_N is the common recursion behind         *)
(*   ABC_DECODER_NORMAL_FORM_HAS_DEGREE_NORMAL and _IS_SMALL_NORMAL.         *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_orbit_normal.ml";;
needs "ABC/abc_witt_ops.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two predicates.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_normal_form_has_degree = new_definition
 `abc_decoder_normal_form_has_degree p s (r:A ring) (w:X->real)
    (g:num->num->num->(X->num)->A) <=>
   !rt. rt IN abc_decoder_root s
        ==> abc_witt_w_deg p s r w (&(abc_decoder_root_step rt))
                           (abc_decoder_entry g rt)`;;

let abc_decoder_normal_form_is_small = new_definition
 `abc_decoder_normal_form_is_small p s (r:A ring) (w:X->real)
    (g:num->num->num->(X->num)->A) <=>
   !rt. rt IN abc_decoder_root s
        ==> abc_witt_w_low p s r w (&1) (abc_decoder_entry g rt)`;;

(* ------------------------------------------------------------------------- *)
(* Normalizing preserves both bounds.                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_NORMAL_FORM_WDEG_LO = prove
 (`!p s (r:A ring) (w:X->real) d n x.
        abc_witt_w_deg p s r w d x
        ==> abc_witt_w_deg p s r w d
              (abc_decoder_normal_form_lo (poly_ring r (:X)) s n x)`,
  ASM_SMT_TAC[abc_witt_w_deg; ABC_DECODER_NORMAL_FORM_SLOT_LO;
    POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO]);;

let ABC_DECODER_NORMAL_FORM_WDEG_HI = prove
 (`!p s (r:A ring) (w:X->real) d n x.
        abc_witt_w_deg p s r w d x
        ==> abc_witt_w_deg p s r w d
              (abc_decoder_normal_form_hi (poly_ring r (:X)) s n x)`,
  ASM_SMT_TAC[abc_witt_w_deg; ABC_DECODER_NORMAL_FORM_SLOT_HI;
    POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO]);;

let ABC_DECODER_NORMAL_FORM_DEGREE_N = prove
 (`!p s (r:A ring) (w:X->real) (d:num#num->real) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r
            (:X)))) /\
        (!rt. rt IN abc_decoder_root s
              ==> abc_witt_w_deg p s r w (d rt) (abc_decoder_entry g rt)) /\
        (!rt k. rt IN abc_decoder_root s /\ k IN abc_decoder_root_mid rt
                ==> d (abc_decoder_root_left rt k) +
                    d (abc_decoder_root_right rt k) <= d rt)
        ==> !rt. rt IN abc_decoder_root s
                 ==> abc_witt_w_deg p s r w (d rt)
                       (abc_decoder_entry
                          (abc_decoder_normal_form_n p s (poly_ring r (:X)) g)
                          rt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n rt. rt IN abc_decoder_root s /\ abc_decoder_root_step rt <= n
           ==> abc_witt_w_deg p s (r:A ring) (w:X->real) (d rt)
                 (abc_decoder_normal_form_splice p s (poly_ring r (:X)) g rt)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [MESON_TAC[ABC_DECODER_ROOT_STEP_POS; LE; LT_REFL]; ALL_TAC] THEN
    X_GEN_TAC `rt:num#num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_SPLICE_EQ] THEN
    MATCH_MP_TAC ABC_WITT_W_DEG_SUB THEN
    ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W; RING_SUM] THEN
    MATCH_MP_TAC ABC_WITT_W_DEG_SUM THEN
    ASM_REWRITE_TAC[FINITE_ABC_DECODER_ROOT_MID] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `abc_decoder_root_left rt k IN abc_decoder_root s /\
      abc_decoder_root_right rt k IN abc_decoder_root s /\
      abc_decoder_root_step (abc_decoder_root_left rt k) <= n /\
      abc_decoder_root_step (abc_decoder_root_right rt k) <= n`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_DECODER_ROOT_LEFT_IN; ABC_DECODER_ROOT_RIGHT_IN;
       ABC_DECODER_ROOT_STEP_LEFT_LT; ABC_DECODER_ROOT_STEP_RIGHT_LT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; ABC_DECODER_NORMAL_FORM_LO_IN;
                 ABC_DECODER_NORMAL_FORM_HI_IN;
                 ABC_DECODER_NORMAL_FORM_SPLICE_IN] THEN
    MATCH_MP_TAC ABC_WITT_W_DEG_MONO THEN
    ASM_SMT_TAC[ABC_WITT_W_DEG_MUL; ABC_DECODER_NORMAL_FORM_LO_IN;
      ABC_DECODER_NORMAL_FORM_HI_IN; ABC_DECODER_NORMAL_FORM_SPLICE_IN;
      ABC_DECODER_NORMAL_FORM_WDEG_LO; ABC_DECODER_NORMAL_FORM_WDEG_HI];
    ALL_TAC] THEN
  X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_N] THEN
  MATCH_MP_TAC ABC_DECODER_NORMAL_FORM_WDEG_LO THEN ASM_MESON_TAC[LE_REFL]);;

let ABC_DECODER_NORMAL_FORM_HAS_DEGREE_NORMAL = prove
 (`!p s (r:A ring) (w:X->real) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        abc_decoder_normal_form_has_degree p s r w g
        ==> abc_decoder_normal_form_has_degree p s r w
              (abc_decoder_normal_form_n p s (poly_ring r (:X)) g)`,
  REWRITE_TAC[abc_decoder_normal_form_has_degree] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `w:X->real`;
                 `\rt. &(abc_decoder_root_step rt):real`;
                 `g:num->num->num->(X->num)->A`]
                     ABC_DECODER_NORMAL_FORM_DEGREE_N) THEN
  ASM_SMT_TAC[ABC_DECODER_ROOT_STEP_ADD]);;

let ABC_DECODER_NORMAL_FORM_IS_SMALL_NORMAL = prove
 (`!p s (r:A ring) (w:X->real) g.
        prime p /\ ~(p = 2) /\
        g IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        abc_decoder_normal_form_is_small p s r w g
        ==> abc_decoder_normal_form_is_small p s r w
              (abc_decoder_normal_form_n p s (poly_ring r (:X)) g)`,
  REWRITE_TAC[abc_decoder_normal_form_is_small; ABC_WITT_WLOW_IFF_WDEG_NEG] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `\i. --((w:X->real) i)`;
                 `\rt:num#num. --(&1):real`;
                 `g:num->num->num->(X->num)->A`]
                     ABC_DECODER_NORMAL_FORM_DEGREE_N) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Carnot degree.                                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_NORMAL_FORM_HAS_DEGREE_MUL = prove
 (`!p s (r:A ring) (w:X->real) g h.
        prime p /\ ~(p = 2) /\
        g IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        h IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        abc_decoder_normal_form_has_degree p s r w g /\
        abc_decoder_normal_form_has_degree p s r w h
        ==> abc_decoder_normal_form_has_degree p s r w
              (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                 g h)`,
  REWRITE_TAC[abc_decoder_normal_form_has_degree] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MUL] THEN
  ASM_SMT_TAC[ABC_WITT_W_DEG_ADD; RING_ADD; RING_SUM;
    ABC_DECODER_NORMAL_FORM_ENTRY_W; ABC_WITT_W_DEG_SUM;
    FINITE_ABC_DECODER_ROOT_MID; ABC_DECODER_ROOT_LEFT_IN;
    ABC_DECODER_ROOT_RIGHT_IN; RING_MUL; ABC_DECODER_ROOT_STEP_ADD;
    REAL_OF_NUM_ADD; ABC_WITT_W_DEG_MUL]);;

let ABC_DECODER_NORMAL_FORM_HAS_DEGREE_ON_SLOT = prove
 (`!p s (r:A ring) (w:X->real) g v.
        abc_decoder_normal_form_has_degree p s r w g /\
        v IN abc_decoder_slot s
        ==> abc_witt_deg r w (abc_decoder_carnot p v)
              (abc_decoder_normal_form_coords g v)`,
  ASM_SMT_TAC[abc_decoder_normal_form_has_degree; IN_ABC_DECODER_SLOT;
    abc_decoder_normal_form_coords; abc_decoder_carnot; abc_decoder_small_wt;
    abc_witt_w_deg; ABC_DECODER_ROOT_STEP_LE]);;

let ABC_DECODER_NORMAL_FORM_HAS_DEGREE_CELL = prove
 (`!p s (r:A ring) (w:X->real) x.
        (!v. v IN abc_decoder_slot s
             ==> abc_witt_deg r w (abc_decoder_carnot p v) (x v))
        ==> abc_decoder_normal_form_has_degree p s r w
              (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x)`,
  REWRITE_TAC[abc_decoder_normal_form_has_degree; abc_witt_w_deg] THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_SLOT_CELL; POLY_RING_CLAUSES;
    ABC_WITT_DEG_ZERO; IN_ABC_DECODER_SLOT; abc_decoder_carnot;
    abc_decoder_small_wt]);;

let ABC_DECODER_NORMAL_FORM_HAS_DEGREE_SIMPLE = prove
 (`!p s (r:A ring) (w:X->real) i y.
        prime p /\ ~(p = 2) /\ i < s /\
        abc_witt_w_deg p s r w (&1) y
        ==> abc_decoder_normal_form_has_degree p s r w
              (abc_decoder_simple (abc_witt_w p s (poly_ring r (:X))) s i y)`,
  ASM_SMT_TAC[abc_decoder_normal_form_has_degree; ABC_DECODER_ENTRY_SIMPLE;
    ABC_DECODER_ROOT_STEP_SIMPLE; ABC_WITT_W_DEG_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Small weight.                                                             *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_NORMAL_FORM_IS_SMALL_MUL = prove
 (`!p s (r:A ring) (w:X->real) g h.
        prime p /\ ~(p = 2) /\
        g IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        h IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        abc_decoder_normal_form_is_small p s r w g /\
        abc_decoder_normal_form_is_small p s r w h
        ==> abc_decoder_normal_form_is_small p s r w
              (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                 g h)`,
  REWRITE_TAC[abc_decoder_normal_form_is_small] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_ENTRY_MUL] THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_ADD THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUM; ABC_DECODER_NORMAL_FORM_ENTRY_W;
               ABC_WITT_W_LOW_ADD] THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_SUM THEN
  ASM_REWRITE_TAC[FINITE_ABC_DECODER_ROOT_MID] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL; ABC_DECODER_NORMAL_FORM_ENTRY_W;
    ABC_DECODER_ROOT_LEFT_IN; ABC_DECODER_ROOT_RIGHT_IN] THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_MONO THEN EXISTS_TAC `&1 + &1` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_W_LOW_MUL; ABC_DECODER_NORMAL_FORM_ENTRY_W;
    ABC_DECODER_ROOT_LEFT_IN; ABC_DECODER_ROOT_RIGHT_IN]);;

let ABC_DECODER_NORMAL_FORM_IS_SMALL_ON_SLOT = prove
 (`!p s (r:A ring) (w:X->real) g v.
        abc_decoder_normal_form_is_small p s r w g /\
        v IN abc_decoder_slot s
        ==> abc_witt_low r w (abc_decoder_small_wt p v)
              (abc_decoder_normal_form_coords g v)`,
  ASM_SMT_TAC[abc_decoder_normal_form_is_small; IN_ABC_DECODER_SLOT;
    abc_decoder_normal_form_coords; abc_decoder_small_wt; abc_witt_w_low;
    ABC_DECODER_ROOT_STEP_LE]);;

let ABC_DECODER_NORMAL_FORM_IS_SMALL_CELL = prove
 (`!p s (r:A ring) (w:X->real) x.
        (!v. v IN abc_decoder_slot s
             ==> abc_witt_low r w (abc_decoder_small_wt p v) (x v))
        ==> abc_decoder_normal_form_is_small p s r w
              (abc_decoder_normal_form_cell p s (poly_ring r (:X)) x)`,
  REWRITE_TAC[abc_decoder_normal_form_is_small; abc_witt_w_low] THEN
  ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_SLOT_CELL; POLY_RING_CLAUSES;
    ABC_WITT_LOW_ZERO; IN_ABC_DECODER_SLOT;
    abc_decoder_small_wt]);;

let ABC_DECODER_NORMAL_FORM_IS_SMALL_SIMPLE = prove
 (`!p s (r:A ring) (w:X->real) i y.
        prime p /\ ~(p = 2) /\ i < s /\
        abc_witt_w_low p s r w (&1) y
        ==> abc_decoder_normal_form_is_small p s r w
              (abc_decoder_simple (abc_witt_w p s (poly_ring r (:X))) s i y)`,
  ASM_SMT_TAC[abc_decoder_normal_form_is_small; ABC_DECODER_ENTRY_SIMPLE;
    ABC_WITT_W_LOW_ZERO]);;

let ABC_DECODER_NORMAL_FORM_SMALL_IDEAL = prove
 (`!p s (r:A ring) (w:X->real).
        prime p /\ ~(p = 2) /\ (!i. &0 <= w i)
        ==> ring_ideal (abc_witt_w p s (poly_ring r (:X)))
              {y | y IN ring_carrier(abc_witt_w p s (poly_ring r (:X))) /\
                   abc_witt_w_low p s r w (&1) y}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_IDEAL; SUBSET; IN_ELIM_THM; RING_0;
    ABC_WITT_W_LOW_ZERO; RING_ADD; ABC_WITT_W_LOW_ADD; RING_MUL] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_MONO THEN EXISTS_TAC `&0 + &1` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC ABC_WITT_W_LOW_MUL THEN ASM_SIMP_TAC[ABC_WITT_W_LOW_ANY]);;

let ABC_DECODER_NORMAL_FORM_SMALL_CRITERION = prove
 (`!p s (r:A ring) (w:X->real) a.
        prime p /\ ~(p = 2) /\ (!i. &0 <= w i) /\
        a IN group_carrier(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
        ==> (abc_decoder_normal_form_is_small p s r w a <=>
             oai_linear_algebra_unitriangular_map
               (ring_coset (abc_witt_w p s (poly_ring r (:X)))
                  {y | y IN ring_carrier(abc_witt_w p s (poly_ring r (:X))) /\
                       abc_witt_w_low p s r w (&1) y})
               (s + 1) a =
             group_id(abc_decoder_g s
               (quotient_ring (abc_witt_w p s (poly_ring r (:X)))
                  {y | y IN ring_carrier(abc_witt_w p s (poly_ring r (:X))) /\
                       abc_witt_w_low p s r w (&1) y})))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = abc_witt_w p s (poly_ring (r:A ring) (:X))` THEN
  ABBREV_TAC `Ij = {y | y IN ring_carrier W /\
                       abc_witt_w_low p s (r:A ring) (w:X->real) (&1) y}` THEN
  SUBGOAL_THEN `ring_ideal W (Ij:(num->(X->num)->A)->bool)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ij"; "W"] THEN
   ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_SMALL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (abc_decoder_g s (W:(num->(X->num)->A) ring),
                        abc_decoder_g s (quotient_ring W Ij))
      (oai_linear_algebra_unitriangular_map (ring_coset W Ij) (s + 1))`
  MP_TAC THENL
   [ASM_SMT_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP;
     RING_HOMOMORPHISM_RING_COSET];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC ABC_DECODER_ENTRY_EXT THEN
    MAP_EVERY EXISTS_TAC [`quotient_ring W (Ij:(num->(X->num)->A)->bool)`;
                          `s:num`] THEN
    ASM_SIMP_TAC[GROUP_ID] THEN X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; ABC_DECODER_ENTRY_ONE;
                 QUOTIENT_RING_0] THEN
    MATCH_MP_TAC(MESON[RING_COSET_EQ_IDEAL]
     `ring_ideal (W:(num->(X->num)->A) ring) Ij /\
      (x:num->(X->num)->A) IN ring_carrier W /\ x IN Ij
      ==> ring_coset W Ij x = Ij`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abc_decoder_entry (a:num->num->num->(X->num)->A) rt IN
                  ring_carrier W` ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W];
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "Ij" THEN ASM_SMT_TAC[abc_decoder_normal_form_is_small];
    REWRITE_TAC[abc_decoder_normal_form_is_small] THEN
    X_GEN_TAC `rt:num#num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `\g:num->num->((num->(X->num)->A)->bool). abc_decoder_entry g
         (rt:num#num)`) THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[ABC_DECODER_ENTRY_MAP; ABC_DECODER_ENTRY_ONE;
                 QUOTIENT_RING_0] THEN
    SUBGOAL_THEN `abc_decoder_entry (a:num->num->num->(X->num)->A) rt IN
                  ring_carrier W` ASSUME_TAC THENL
     [ASM_SMT_TAC[ABC_DECODER_NORMAL_FORM_ENTRY_W];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN
    EXPAND_TAC "Ij" THEN SIMP_TAC[IN_ELIM_THM]]);;

let ABC_DECODER_NORMAL_FORM_IS_SMALL_CONJ = prove
 (`!p s (r:A ring) (w:X->real) g h.
        prime p /\ ~(p = 2) /\ (!i. &0 <= w i) /\
        g IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        h IN group_carrier
               (abc_decoder_g s (abc_witt_w p s (poly_ring r (:X)))) /\
        abc_decoder_normal_form_is_small p s r w g
        ==> abc_decoder_normal_form_is_small p s r w
              (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                 (group_mul(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                    h g)
                 (group_inv(abc_decoder_g s (abc_witt_w p s (poly_ring r (:X))))
                    h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `w:X->real`;
                 `g:num->num->num->(X->num)->A`]
                     ABC_DECODER_NORMAL_FORM_SMALL_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_SMALL_CRITERION; GROUP_MUL; GROUP_INV]
      THEN
  ABBREV_TAC `W = abc_witt_w p s (poly_ring (r:A ring) (:X))` THEN
  ABBREV_TAC `Ij = {y | y IN ring_carrier W /\
                        abc_witt_w_low p s (r:A ring) (w:X->real) (&1) y}` THEN
  SUBGOAL_THEN `ring_ideal W (Ij:(num->(X->num)->A)->bool)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ij"; "W"] THEN
    ASM_SIMP_TAC[ABC_DECODER_NORMAL_FORM_SMALL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (abc_decoder_g s (W:(num->(X->num)->A) ring),
                        abc_decoder_g s (quotient_ring W Ij))
      (oai_linear_algebra_unitriangular_map (ring_coset W Ij) (s + 1))`
  MP_TAC THENL
   [ASM_SMT_TAC[abc_decoder_g; OAI_LINEAR_ALGEBRA_UNITRIANGULAR_MAP;
     RING_HOMOMORPHISM_RING_COSET];
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RID; GROUP_MUL_RINV]);;

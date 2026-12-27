(* ========================================================================= *)
(* Interpolation on Witt grids: the selector sel (indicator of zero on the   *)
(* q^n grid, a cardinal polynomial), its transport along ring maps, its      *)
(* values on differences of encodings, componentwise encodings of tuples     *)
(* of labels, and the interpolation of products of selectors of integer      *)
(* forms from a larger grid with weights independent of the parameters.      *)
(*                                                                           *)
(* Encoding. Truncated Witt vectors and grids are those of                   *)
(* Tensor/rh_marginal_witt_packing.ml: for a ring r:A ring the Witt ring is  *)
(* rh_marginal_witt_packing_witt q e r (vectors num->A with coefficients     *)
(* x i, i < e), the map of Witt vectors along f is                           *)
(* rh_marginal_witt_packing_map e f, and a grid is a pair (grid, enc) with   *)
(* rh_marginal_witt_packing_grid q e n k grid enc for a field k:A ring;      *)
(* tuples of n residues modulo q^e are the elements of the carrier of        *)
(* product_group of the indices i < n and                                    *)
(* ring_additive_group (integer_mod_ring (q EXP e)).                         *)
(*  - The selector is rh_marginal_witt_packing_sel q e r n x, a product      *)
(*    over the coefficients i < e (ring_product).                            *)
(*  - rh_marginal_witt_packing_grid_vec n enc y j is the encoding of the     *)
(*    tuple i |-> y i j restricted to i < n (RESTRICTION, so that it is in   *)
(*    the carrier of the product group).                                     *)
(*  - RH_MARGINAL_WITT_PACKING_INTERPOLATION: the labels and the indices     *)
(*    are finite sets As:V->bool and Is:I->bool, the integer forms are       *)
(*    L:I->V->int; the sum over the y is ring_sum over the set of the        *)
(*    restricted functions y (cartesian_product of i < n + c and of As,      *)
(*    with values in the carrier of integer_mod_ring (q EXP e)); the         *)
(*    integer multiple L i j times a Witt vector is multiplication by        *)
(*    ring_of_int in the Witt ring; the weights kk take values in the        *)
(*    carrier of k on these y.                                               *)
(*  - The hypotheses are prime q and field k; Witt vector arguments are in   *)
(*    the carrier of the Witt ring.                                          *)
(*  - The lemmas RH_MARGINAL_WITT_INTERP_... are auxiliary. For the degree   *)
(*    bound (RH_MARGINAL_WITT_INTERP_POLY) the polynomial is formed over k   *)
(*    with the parameters as constants, and its degree is bounded uniformly  *)
(*    by bounding the coordinates of the Witt operations on vectors of       *)
(*    polynomials (RH_MARGINAL_WITT_INTERP_DEG_SUBST, _C_OP, _C_SUM); the    *)
(*    nodes are those of RH_MARGINAL_WITT_INTERP_NODES, and the final proof  *)
(*    uses TR_GRID_EVAL_MV_L_INTERP (Tensor/tr_shared_grid_mv.ml).           *)
(*                                                                           *)
(* Priority: prioritize_num; integers and ring elements are typed.           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_marginal_witt_packing.ml";;
needs "Tensor/tr_shared_grid_mv.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The selector.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_witt_packing_sel = new_definition
 `rh_marginal_witt_packing_sel (q:num) (e:num) (r:A ring) (n:num) (x:num->A) =
        ring_product r {i | i < e}
          (\i. ring_sub r (ring_1 r) (ring_pow r (x i) (q EXP n - 1)))`;;

let RH_MARGINAL_WITT_INTERP_WITT_COEFF = prove
 (`!q e (r:A ring) x.
        prime q /\ x IN ring_carrier(rh_marginal_witt_packing_witt q e r)
        ==> (!i. i < e ==> x i IN ring_carrier r) /\
            (!i. ~(i < e) ==> x i = ARB)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN ring_carrier(rh_marginal_witt_packing_witt q e (r:A ring))` THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT; rh_marginal_witt_packing_witt_carrier;
    IN_CARTESIAN_PRODUCT; IN_ELIM_THM; EXTENSIONAL]);;

let RH_MARGINAL_WITT_INTERP_WITT_EXT = prove
 (`!q e (r:A ring) x y.
        prime q /\ x IN ring_carrier(rh_marginal_witt_packing_witt q e r) /\
        y IN ring_carrier(rh_marginal_witt_packing_witt q e r) /\
        (!i. i < e ==> x i = y i)
        ==> x = y`,
  ASM_SMT_TAC[FUN_EQ_THM; RH_MARGINAL_WITT_INTERP_WITT_COEFF]);;

let RH_MARGINAL_WITT_INTERP_WITT_IN = prove
 (`!q e (r:A ring) x.
        prime q
        ==> (x IN ring_carrier(rh_marginal_witt_packing_witt q e r) <=>
             (!i. i < e ==> x i IN ring_carrier r) /\
             (!i. ~(i < e) ==> x i = ARB))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT;
               rh_marginal_witt_packing_witt_carrier;
               IN_CARTESIAN_PRODUCT; IN_ELIM_THM; EXTENSIONAL] THEN
  MESON_TAC[]);;

let RH_MARGINAL_WITT_PACKING_MAP_SEL = prove
 (`!q e (r:A ring) (s:B ring) f n x.
        prime q /\ ring_homomorphism(r,s) f /\
        x IN ring_carrier(rh_marginal_witt_packing_witt q e r)
        ==> f (rh_marginal_witt_packing_sel q e r n x) =
            rh_marginal_witt_packing_sel q e s n
              (rh_marginal_witt_packing_map e f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < e ==> (x:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_WITT_COEFF]; ALL_TAC] THEN
  REWRITE_TAC[rh_marginal_witt_packing_sel] THEN
  MP_TAC(ISPECL
   [`\i. ring_sub r (ring_1 r) (ring_pow r ((x:num->A) i) (q EXP n - 1))`;
    `{i:num | i < e}`]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (ASSUME `ring_homomorphism(r:A ring,s:B ring) f`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUB; RING_1; RING_POW] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; o_THM; RH_MARGINAL_WITT_PACKING_COEFF_MAP; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_POW; RING_1; RING_POW]);;

let RH_MARGINAL_WITT_INTERP_EXP_PRED = prove
 (`!q n. prime q /\ ~(n = 0) ==> ~(q EXP n - 1 = 0)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `q <= q EXP n` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN ASM_SMT_TAC[LE_EXP];
    ASM_ARITH_TAC]);;

let RH_MARGINAL_WITT_PACKING_SEL_SUB_ENC = prove
 (`!q e n (k:A ring) grid enc x y.
        rh_marginal_witt_packing_grid q e n k grid enc /\ ~(n = 0) /\
        x IN group_carrier
               (product_group {i | i < n}
                  (\i. ring_additive_group (integer_mod_ring (q EXP e)))) /\
        y IN group_carrier
               (product_group {i | i < n}
                  (\i. ring_additive_group (integer_mod_ring (q EXP e))))
        ==> rh_marginal_witt_packing_sel q e k n
              (ring_sub (rh_marginal_witt_packing_witt q e k) (enc x) (enc y)) =
            if x = y then ring_1 k else ring_0 k`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G = product_group {i | i < n}
                    (\i. ring_additive_group (integer_mod_ring (q EXP e)))` THEN
  ABBREV_TAC `W = rh_marginal_witt_packing_witt q e (k:A ring)` THEN
  ASM_REWRITE_TAC[rh_marginal_witt_packing_grid] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < e ==> (ring_0 W:num->A) i = ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT;
                 rh_marginal_witt_packing_witt_zero; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN group_carrier G ==> (enc:(num->int)->num->A) u IN
                    ring_carrier W` ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_homomorphism (G, ring_additive_group W)
                                       (enc:(num->int)->num->A)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_marginal_witt_packing_sel] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[RING_SUB_REFL; RING_PRODUCT_EQ_1; RING_POW_ZERO; RING_SUB_RZERO;
     RING_1; RH_MARGINAL_WITT_INTERP_EXP_PRED];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub W ((enc:(num->int)->num->A) x) (enc y)` THEN
  SUBGOAL_THEN `(d:num->A) IN ring_carrier (W:(num->A) ring)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < e ==> (d:num->A) i IN grid` ASSUME_TAC THENL
   [SUBGOAL_THEN `d = (enc:(num->int)->num->A)
                        (group_mul G x (group_inv G y))` SUBST1_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_INV; GROUP_INV; RING_ADDITIVE_GROUP;
       ring_sub];
      ASM_SMT_TAC[GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i. i < e /\ ~((d:num->A) i = ring_0 k)` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[RING_SUB_EQ_0; RH_MARGINAL_WITT_INTERP_WITT_EXT;
      RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:num` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_SUB_RZERO; RING_SUB_REFL; RING_1; group_homomorphism; RING_ADDITIVE_GROUP;
    GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Componentwise encoding of tuples of labels.                               *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_witt_packing_grid_vec = new_definition
 `rh_marginal_witt_packing_grid_vec (n:num) (enc:(num->int)->num->A)
                                    (y:num->V->int) (j:V) =
        enc (RESTRICTION {i | i < n} (\i. y i j))`;;

(* ------------------------------------------------------------------------- *)
(* Interpolation of products of selectors.                                   *)
(* ------------------------------------------------------------------------- *)

let RH_MARGINAL_WITT_INTERP_DEG_MUL = prove
 (`!(r:A ring) (s:V->bool) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_deg r (ring_mul (poly_ring r s) p q) <=
            poly_deg r p + poly_deg r q`,
  ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; POLY_DEG_MUL_LE]);;

let RH_MARGINAL_WITT_INTERP_DEG_POW = prove
 (`!(r:A ring) (s:V->bool) p n.
        p IN ring_carrier(poly_ring r s)
        ==> poly_deg r (ring_pow (poly_ring r s) p n) <= n * poly_deg r p`,
  ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; POLY_DEG_POW_LE]);;

let RH_MARGINAL_WITT_INTERP_DEG_SUB = prove
 (`!(r:A ring) (s:V->bool) p q.
        p IN ring_carrier(poly_ring r s) /\ q IN ring_carrier(poly_ring r s)
        ==> poly_deg r (ring_sub (poly_ring r s) p q) <=
            MAX (poly_deg r p) (poly_deg r q)`,
  ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; POLY_DEG_SUB_LE]);;

let RH_MARGINAL_WITT_INTERP_DEG_SUBST = prove
 (`!(r:A ring) (k:B ring) (u:W->bool) (s:V->bool) h x p D.
        p IN ring_carrier(poly_ring r u) /\
        (!c. c IN ring_carrier r
             ==> h c IN ring_carrier(poly_ring k s) /\ poly_deg k (h c) = 0) /\
        (!v. v IN u ==> x v IN ring_carrier(poly_ring k s) /\
                        poly_deg k (x v) <= D)
        ==> poly_deg k (poly_extend (r,poly_ring k s) h x p) <=
            poly_deg r p * D`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_extend] THEN
  MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIALS_FINITE]; ALL_TAC] THEN
  X_GEN_TAC `m:W->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p:(W->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:(W->num)->A) IN ring_carrier(poly_ring r u)` THEN
    SIMP_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `monomial (u:W->bool) m` MP_TAC THENL
   [ASM_SMT_TAC[POLY_MONOMIALS]; REWRITE_TAC[monomial] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN monomial_vars m
        ==> (x:W->(V->num)->B) i IN ring_carrier(poly_ring k s) /\
            poly_deg k (x i) <= D`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_MARGINAL_WITT_INTERP_DEG_MUL o
    lhand o snd) THEN
  ASM_SIMP_TAC[RING_PRODUCT] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> x <= 0 + b ==> x <= c`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_RING_PRODUCT_LE o
    lhand o snd) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC LE_TRANS `nsum (monomial_vars m) (\i. (m:W->num) i * D)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[NSUM_LE; LE_TRANS; RH_MARGINAL_WITT_INTERP_DEG_POW; LE_MULT_LCANCEL];
    REWRITE_TAC[NSUM_RMUL; GSYM monomial_deg; LE_MULT_RCANCEL] THEN
    ASM_SMT_TAC[MONOMIAL_DEG_LE_POLY_DEG; IN_POLY_RING_CARRIER]]);;

let RH_MARGINAL_WITT_INTERP_OP_COORD = prove
 (`!q e (r:A ring) X Y t.
        prime q /\ t < e
        ==> ring_add (rh_marginal_witt_packing_witt q e r) X Y t =
            poly_extend (integer_ring,r) (ring_of_int r)
              (\v. if FST v then X(SND v) else Y(SND v)) (witt_add_poly q t) /\
            ring_mul (rh_marginal_witt_packing_witt q e r) X Y t =
            poly_extend (integer_ring,r) (ring_of_int r)
              (\v. if FST v then X(SND v) else Y(SND v)) (witt_mul_poly q t)`,
  SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT; rh_marginal_witt_packing_witt_add;
           rh_marginal_witt_packing_witt_mul; RESTRICTION; IN_ELIM_THM]);;

let RH_MARGINAL_WITT_INTERP_WITT_DEG_BOUND = prove
 (`!q e. ?dW. 1 <= dW /\
              !t. t < e
                  ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                      poly_deg integer_ring (witt_mul_poly q t) <= dW`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `nsum {t | t < e}
                (\t. poly_deg integer_ring (witt_add_poly q t) +
                     poly_deg integer_ring (witt_mul_poly q t)) + 1` THEN
  ASM_SMT_TAC[NSUM_DELETE; FINITE_NUMSEG_LT]);;

let RH_MARGINAL_WITT_INTERP_DEG_OF_INT = prove
 (`!(k:A ring) (s:U->bool) c. poly_deg k (ring_of_int (poly_ring k s) c) = 0`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_POLY_CONST; POLY_DEG_CONST]);;

let RH_MARGINAL_WITT_INTERP_ONE_LE_EXP = prove
 (`!v d. 1 <= v ==> 1 <= v EXP d`,
  REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0] THEN ARITH_TAC);;

let RH_MARGINAL_WITT_INTERP_C_OP = prove
 (`!q e (k:A ring) (s:U->bool) dW D X Y.
        prime q /\
        (!t. t < e ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                       poly_deg integer_ring (witt_mul_poly q t) <= dW) /\
        X IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
        Y IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
        (!t. t < e ==> poly_deg k (X t) <= D /\ poly_deg k (Y t) <= D)
        ==> (!t. t < e
                 ==> poly_deg k
                       (ring_add (rh_marginal_witt_packing_witt q e
                                    (poly_ring k s)) X Y t) <= dW * D) /\
            (!t. t < e
                 ==> poly_deg k
                       (ring_mul (rh_marginal_witt_packing_witt q e
                                    (poly_ring k s)) X Y t) <= dW * D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_INTERP_OP_COORD] THENL
   [TRANS_TAC LE_TRANS `poly_deg integer_ring (witt_add_poly q t) * D`;
    TRANS_TAC LE_TRANS `poly_deg integer_ring (witt_mul_poly q t) * D`] THEN
  ASM_SMT_TAC[LE_MULT_RCANCEL; RH_MARGINAL_WITT_INTERP_DEG_SUBST; WITT_ADD_POLY; WITT_MUL_POLY;
    RING_OF_INT; RH_MARGINAL_WITT_INTERP_DEG_OF_INT; RH_MARGINAL_WITT_INTERP_WITT_COEFF]);;

let RH_MARGINAL_WITT_INTERP_C_ZERO = prove
 (`!q e (k:A ring) (s:U->bool).
        prime q
        ==> !t. t < e
                ==> poly_deg k
                      (ring_0 (rh_marginal_witt_packing_witt q e
                                 (poly_ring k s)) t) = 0`,
  SIMP_TAC[RH_MARGINAL_WITT_PACKING_WITT; rh_marginal_witt_packing_witt_zero;
           RESTRICTION; IN_ELIM_THM; POLY_RING_CLAUSES; POLY_DEG_0]);;

let RH_MARGINAL_WITT_INTERP_C_CONST = prove
 (`!q e (k:A ring) (s:U->bool) a.
        prime q /\ a IN ring_carrier(rh_marginal_witt_packing_witt q e k)
        ==> rh_marginal_witt_packing_map e (poly_const k) a IN
            ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`;
                 `poly_ring (k:A ring) (s:U->bool)`;
                 `poly_const (k:A ring):A->(U->num)->A`]
    RH_MARGINAL_WITT_PACKING_MAP_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_MARGINAL_WITT_INTERP_C_CONST_DEG = prove
 (`!e (k:A ring) a t.
        t < e
        ==> poly_deg k
              (rh_marginal_witt_packing_map e
                 (poly_const k:A->(U->num)->A) a t) = 0`,
  SIMP_TAC[RH_MARGINAL_WITT_PACKING_COEFF_MAP; POLY_DEG_CONST]);;

let RH_MARGINAL_WITT_INTERP_C_VAR = prove
 (`!q e (k:A ring) (s:(V#num)->bool) j.
        prime q /\ (!t. t < e ==> (j,t) IN s)
        ==> RESTRICTION {t | t < e} (\t. poly_var k (j,t)) IN
            ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
            !t. t < e
                ==> poly_deg k (RESTRICTION {t | t < e}
                                  (\t. poly_var k (j,t)) t) <= 1`,
  ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_WITT_IN; RESTRICTION; POLY_VAR; POLY_DEG_VAR]);;

let RH_MARGINAL_WITT_INTERP_C_SUM = prove
 (`!q e (k:A ring) (s:U->bool) dW D (f:K->num->(U->num)->A) J.
        prime q /\ 1 <= dW /\
        (!t. t < e ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                       poly_deg integer_ring (witt_mul_poly q t) <= dW) /\
        FINITE J /\
        (!j. j IN J
             ==> f j IN ring_carrier(rh_marginal_witt_packing_witt q e
                                       (poly_ring k s)) /\
                 !t. t < e ==> poly_deg k (f j t) <= D)
        ==> ring_sum (rh_marginal_witt_packing_witt q e (poly_ring k s)) J f IN
            ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
            !t. t < e
                ==> poly_deg k
                      (ring_sum (rh_marginal_witt_packing_witt q e
                                   (poly_ring k s)) J f t) <=
                    dW EXP (CARD J) * D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `!j. j IN J
        ==> (f:K->num->(U->num)->A) j IN
            ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
            !t. t < e ==> poly_deg k (f j t) <= D` THEN
  UNDISCH_TAC `FINITE(J:K->bool)` THEN
  SPEC_TAC(`J:K->bool`,`J:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_0; RH_MARGINAL_WITT_INTERP_C_ZERO;
                 LE_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `J:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; RING_ADD] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`; `s:U->bool`; `dW:num`;
                 `dW EXP CARD(J:K->bool) * D`; `(f:K->num->(U->num)->A) a`;
                 `ring_sum (rh_marginal_witt_packing_witt q e (poly_ring k s))
                    J (f:K->num->(U->num)->A)`]
    RH_MARGINAL_WITT_INTERP_C_OP) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t':num` THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS `D:num` THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `D = 1 * D`] THEN
    ASM_SMT_TAC[LE_MULT_RCANCEL; RH_MARGINAL_WITT_INTERP_ONE_LE_EXP];
    DISCH_THEN(MP_TAC o SPEC `t:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[EXP; MULT_ASSOC]]);;

let RH_MARGINAL_WITT_INTERP_C_SEL = prove
 (`!q e (k:A ring) (s:U->bool) n X D.
        prime q /\
        X IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
        (!t. t < e ==> poly_deg k (X t) <= D)
        ==> rh_marginal_witt_packing_sel q e (poly_ring k s) n X IN
            ring_carrier(poly_ring k s) /\
            poly_deg k (rh_marginal_witt_packing_sel q e (poly_ring k s) n X)
            <= e * (q EXP n * D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t < e ==> (X:num->(U->num)->A) t IN
                              ring_carrier(poly_ring k s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_WITT_COEFF]; ALL_TAC] THEN
  REWRITE_TAC[rh_marginal_witt_packing_sel; RING_PRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_RING_PRODUCT_LE o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUB; RING_1; RING_POW] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c`) THEN
  TRANS_TAC LE_TRANS `nsum {t:num | t < e} (\t. q EXP n * D)` THEN
  CONJ_TAC THENL
   [ALL_TAC; SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]] THEN
  MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_DEG_SUB; RING_1; RING_POW; POLY_RING; POLY_DEG_1; LE_TRANS;
    RH_MARGINAL_WITT_INTERP_DEG_POW; LE_MULT2]);;

let RH_MARGINAL_WITT_INTERP_C_PRODUCT = prove
 (`!(k:A ring) (s:U->bool) (g:K->(U->num)->A) J M.
        FINITE J /\
        (!i. i IN J ==> g i IN ring_carrier(poly_ring k s) /\
                        poly_deg k (g i) <= M)
        ==> poly_deg k (ring_product (poly_ring k s) J g) <= CARD J * M`,
  ASM_SMT_TAC[POLY_DEG_RING_PRODUCT_LE; LE_TRANS; NSUM_LE; NSUM_CONST]);;

let RH_MARGINAL_WITT_INTERP_CONST_HOM = prove
 (`!q e (k:A ring) (s:U->bool).
        prime q
        ==> ring_homomorphism(rh_marginal_witt_packing_witt q e k,
                              rh_marginal_witt_packing_witt q e (poly_ring k s))
                             (rh_marginal_witt_packing_map e (poly_const k))`,
  ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_MAP_HOM; RING_HOMOMORPHISM_POLY_CONST]);;

let RH_MARGINAL_WITT_INTERP_C_OF_INT = prove
 (`!q e (k:A ring) (s:U->bool) z.
        prime q
        ==> !t. t < e
                ==> poly_deg k
                      (ring_of_int (rh_marginal_witt_packing_witt q e
                                      (poly_ring k s)) z t) = 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:int` o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT o
    MATCH_MP (SPEC_ALL RH_MARGINAL_WITT_INTERP_CONST_HOM)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_MARGINAL_WITT_PACKING_COEFF_MAP; POLY_DEG_CONST]);;

let RH_MARGINAL_WITT_INTERP_C_ADD = prove
 (`!q e (k:A ring) (s:U->bool) dW D X Y.
        prime q /\
        (!t. t < e ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                       poly_deg integer_ring (witt_mul_poly q t) <= dW) /\
        (X IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
         !t. t < e ==> poly_deg k (X t) <= D) /\
        (Y IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
         !t. t < e ==> poly_deg k (Y t) <= D)
        ==> ring_add (rh_marginal_witt_packing_witt q e (poly_ring k s)) X Y IN
            ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
            !t. t < e
                ==> poly_deg k
                      (ring_add (rh_marginal_witt_packing_witt q e
                                   (poly_ring k s)) X Y t) <= dW * D`,
  ASM_SMT_TAC[RING_ADD; RH_MARGINAL_WITT_INTERP_C_OP]);;

let RH_MARGINAL_WITT_INTERP_C_MUL = prove
 (`!q e (k:A ring) (s:U->bool) dW D X Y.
        prime q /\
        (!t. t < e ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                       poly_deg integer_ring (witt_mul_poly q t) <= dW) /\
        (X IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
         !t. t < e ==> poly_deg k (X t) <= D) /\
        (Y IN ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
         !t. t < e ==> poly_deg k (Y t) <= D)
        ==> ring_mul (rh_marginal_witt_packing_witt q e (poly_ring k s)) X Y IN
            ring_carrier(rh_marginal_witt_packing_witt q e (poly_ring k s)) /\
            !t. t < e
                ==> poly_deg k
                      (ring_mul (rh_marginal_witt_packing_witt q e
                                   (poly_ring k s)) X Y t) <= dW * D`,
  ASM_SMT_TAC[RING_MUL; RH_MARGINAL_WITT_INTERP_C_OP]);;

let RH_MARGINAL_WITT_INTERP_V_CLASS = prove
 (`!q e (k:A ring) (As:V->bool) (L:V->int) dW x y.
        prime q /\ FINITE As /\ 1 <= dW /\
        (!t. t < e ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                       poly_deg integer_ring (witt_mul_poly q t) <= dW) /\
        x IN ring_carrier(rh_marginal_witt_packing_witt q e k) /\
        y IN ring_carrier(rh_marginal_witt_packing_witt q e k)
        ==> ring_sub
              (rh_marginal_witt_packing_witt q e
                 (poly_ring k (As CROSS {t | t < e})))
              (ring_mul
                 (rh_marginal_witt_packing_witt q e
                    (poly_ring k (As CROSS {t | t < e})))
                 (rh_marginal_witt_packing_map e (poly_const k) x)
                 (ring_sum
                    (rh_marginal_witt_packing_witt q e
                       (poly_ring k (As CROSS {t | t < e}))) As
                    (\j. ring_mul
                           (rh_marginal_witt_packing_witt q e
                              (poly_ring k (As CROSS {t | t < e})))
                           (ring_of_int
                              (rh_marginal_witt_packing_witt q e
                                 (poly_ring k (As CROSS {t | t < e})))
                              (L j))
                           (RESTRICTION {t | t < e} (\t. poly_var k (j,t))))))
              (rh_marginal_witt_packing_map e (poly_const k) y) IN
            ring_carrier(rh_marginal_witt_packing_witt q e
                           (poly_ring k (As CROSS {t | t < e}))) /\
            !t. t < e
                ==> poly_deg k
                     (ring_sub
                       (rh_marginal_witt_packing_witt q e
                          (poly_ring k (As CROSS {t | t < e})))
                       (ring_mul
                          (rh_marginal_witt_packing_witt q e
                             (poly_ring k (As CROSS {t | t < e})))
                          (rh_marginal_witt_packing_map e (poly_const k) x)
                          (ring_sum
                             (rh_marginal_witt_packing_witt q e
                                (poly_ring k (As CROSS {t | t < e}))) As
                             (\j. ring_mul
                                    (rh_marginal_witt_packing_witt q e
                                       (poly_ring k (As CROSS {t | t < e})))
                                    (ring_of_int
                                       (rh_marginal_witt_packing_witt q e
                                          (poly_ring k (As CROSS {t | t < e})))
                                       (L j))
                                    (RESTRICTION {t | t < e}
                                       (\t. poly_var k (j,t))))))
                       (rh_marginal_witt_packing_map e (poly_const k) y) t)
                    <= dW * (dW * (dW EXP CARD As * (dW * 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t < e ==> !j. j IN As ==> (j:V,t) IN As CROSS {t | t < e}`
  ASSUME_TAC THENL [SIMP_TAC[IN_CROSS; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`q:num`; `e:num`; `k:A ring`;
                 `(As:V->bool) CROSS {t:num | t < e}`]
    RH_MARGINAL_WITT_INTERP_CONST_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_NEG th);
                                ASSUME `(y:num->A) IN
                         ring_carrier(rh_marginal_witt_packing_witt q e k)`]) THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_C_ADD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_MARGINAL_WITT_INTERP_C_CONST;
                 RH_MARGINAL_WITT_INTERP_C_CONST_DEG; RING_NEG; LE_0]] THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_C_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_MARGINAL_WITT_INTERP_C_CONST;
                 RH_MARGINAL_WITT_INTERP_C_CONST_DEG; LE_0]; ALL_TAC] THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_C_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_C_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT; RH_MARGINAL_WITT_INTERP_C_OF_INT; LE_0];
    MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_C_VAR THEN ASM_SIMP_TAC[]]);;

let RH_MARGINAL_WITT_INTERP_V_EVAL = prove
 (`!q e (k:A ring) (As:V->bool) (L:V->int) x y (w:V->num->A).
        prime q /\ FINITE As /\
        x IN ring_carrier(rh_marginal_witt_packing_witt q e k) /\
        y IN ring_carrier(rh_marginal_witt_packing_witt q e k) /\
        (!j. j IN As
             ==> w j IN ring_carrier(rh_marginal_witt_packing_witt q e k))
        ==> rh_marginal_witt_packing_map e
              (\p. poly_evaluate k p
                     (RESTRICTION (As CROSS {t | t < e})
                        (\v. w (FST v) (SND v))))
              (ring_sub
                (rh_marginal_witt_packing_witt q e
                   (poly_ring k (As CROSS {t | t < e})))
                (ring_mul
                   (rh_marginal_witt_packing_witt q e
                      (poly_ring k (As CROSS {t | t < e})))
                   (rh_marginal_witt_packing_map e (poly_const k) x)
                   (ring_sum
                      (rh_marginal_witt_packing_witt q e
                         (poly_ring k (As CROSS {t | t < e}))) As
                      (\j. ring_mul
                             (rh_marginal_witt_packing_witt q e
                                (poly_ring k (As CROSS {t | t < e})))
                             (ring_of_int
                                (rh_marginal_witt_packing_witt q e
                                   (poly_ring k (As CROSS {t | t < e})))
                                (L j))
                             (RESTRICTION {t | t < e}
                                (\t. poly_var k (j,t))))))
                (rh_marginal_witt_packing_map e (poly_const k) y)) =
            ring_sub (rh_marginal_witt_packing_witt q e k)
              (ring_mul (rh_marginal_witt_packing_witt q e k) x
                 (ring_sum (rh_marginal_witt_packing_witt q e k) As
                    (\j. ring_mul (rh_marginal_witt_packing_witt q e k)
                           (ring_of_int (rh_marginal_witt_packing_witt q e k)
                              (L j))
                           (w j))))
              y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = (As:V->bool) CROSS {t:num | t < e}` THEN
  ABBREV_TAC `cw = RESTRICTION S (\v. (w:V->num->A) (FST v) (SND v))` THEN
  SUBGOAL_THEN `!j t. j IN As /\ t < e ==> (j:V,t) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN SIMP_TAC[IN_CROSS; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j t. j IN As /\ t < e
          ==> (cw:V#num->A) (j,t) = w j t /\ w j t IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RESTRICTION; RH_MARGINAL_WITT_INTERP_WITT_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring k S,k) (\p. poly_evaluate k p (cw:V#num->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `ph = rh_marginal_witt_packing_map e
                      (\p. poly_evaluate (k:A ring) p (cw:V#num->A))` THEN
  ABBREV_TAC `WP = rh_marginal_witt_packing_witt q e
                     (poly_ring (k:A ring) (S:(V#num)->bool))` THEN
  SUBGOAL_THEN
   `ring_homomorphism (WP,(rh_marginal_witt_packing_witt q e k))
                      (ph:(num->((V#num)->num)->A)->num->A)`
  (LABEL_TAC "ph") THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_PACKING_MAP_HOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (rh_marginal_witt_packing_witt q e k)
        ==> rh_marginal_witt_packing_map e (poly_const k) a IN
            ring_carrier (WP:(num->((V#num)->num)->A) ring) /\
            (ph:(num->((V#num)->num)->A)->num->A)
              (rh_marginal_witt_packing_map e (poly_const k) a) = a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_C_CONST]; ALL_TAC] THEN
    EXPAND_TAC "ph" THEN
    REWRITE_TAC[FUN_EQ_THM; rh_marginal_witt_packing_map; RESTRICTION;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[POLY_EVALUATE_CONST; RH_MARGINAL_WITT_INTERP_WITT_COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN As
        ==> RESTRICTION {t | t < e} (\t. poly_var k (j:V,t)) IN
            ring_carrier WP /\
            (ph:(num->((V#num)->num)->A)->num->A)
              (RESTRICTION {t | t < e} (\t. poly_var k (j,t))) = w j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:V` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_C_VAR]; ALL_TAC] THEN
    EXPAND_TAC "ph" THEN
    REWRITE_TAC[FUN_EQ_THM; rh_marginal_witt_packing_map; RESTRICTION;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[POLY_EVALUATE_VAR; RH_MARGINAL_WITT_INTERP_WITT_COEFF];
    ALL_TAC] THEN
  USE_THEN "ph" (fun th ->
    ASM_SIMP_TAC[RING_MUL; RING_SUM; RING_OF_INT;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 REWRITE_RULE[o_DEF] (MATCH_MP RING_HOMOMORPHISM_SUM th)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT; MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

let RH_MARGINAL_WITT_INTERP_SEL_IN = prove
 (`!q e (r:A ring) n x.
        rh_marginal_witt_packing_sel q e r n x IN ring_carrier r`,
  REWRITE_TAC[rh_marginal_witt_packing_sel; RING_PRODUCT]);;

let RH_MARGINAL_WITT_INTERP_POLY = prove
 (`!q e (k:A ring) (As:V->bool) (Is:I->bool) (L:I->V->int) dW n a b.
     prime q /\ FINITE As /\ FINITE Is /\ 1 <= dW /\
     (!t. t < e ==> poly_deg integer_ring (witt_add_poly q t) <= dW /\
                    poly_deg integer_ring (witt_mul_poly q t) <= dW) /\
     (!i. i IN Is
          ==> a i IN ring_carrier(rh_marginal_witt_packing_witt q e k) /\
              b i IN ring_carrier(rh_marginal_witt_packing_witt q e k))
     ==> ?p. p IN ring_carrier(poly_ring k (As CROSS {t | t < e})) /\
             poly_deg k p <=
             CARD Is *
             (e * (q EXP n * (dW * (dW * (dW EXP CARD As * (dW * 1)))))) /\
             !w. (!j. j IN As
                      ==> w j IN ring_carrier(rh_marginal_witt_packing_witt q e k))
                 ==> poly_evaluate k p
                       (RESTRICTION (As CROSS {t | t < e})
                          (\v. w (FST v) (SND v))) =
                     ring_product k Is
                       (\i. rh_marginal_witt_packing_sel q e k n
                              (ring_sub (rh_marginal_witt_packing_witt q e k)
                                 (ring_mul (rh_marginal_witt_packing_witt q e k)
                                    (a i)
                                    (ring_sum
                                       (rh_marginal_witt_packing_witt q e k) As
                                       (\j. ring_mul
                                              (rh_marginal_witt_packing_witt q e k)
                                              (ring_of_int
                                                 (rh_marginal_witt_packing_witt q e k)
                                                 (L i j))
                                              (w j))))
                                 (b i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `VV = \i. ring_sub
              (rh_marginal_witt_packing_witt q e
                 (poly_ring (k:A ring) ((As:V->bool) CROSS {t | t < e})))
              (ring_mul
                 (rh_marginal_witt_packing_witt q e
                    (poly_ring k (As CROSS {t | t < e})))
                 (rh_marginal_witt_packing_map e (poly_const k)
                    ((a:I->num->A) i))
                 (ring_sum
                    (rh_marginal_witt_packing_witt q e
                       (poly_ring k (As CROSS {t | t < e}))) As
                    (\j. ring_mul
                           (rh_marginal_witt_packing_witt q e
                              (poly_ring k (As CROSS {t | t < e})))
                           (ring_of_int
                              (rh_marginal_witt_packing_witt q e
                                 (poly_ring k (As CROSS {t | t < e})))
                              ((L:I->V->int) i j))
                           (RESTRICTION {t | t < e} (\t. poly_var k (j,t))))))
              (rh_marginal_witt_packing_map e (poly_const k)
                 ((b:I->num->A) i))` THEN
  SUBGOAL_THEN
   `!i. i IN Is
        ==> (VV:I->num->((V#num)->num)->A) i IN
            ring_carrier(rh_marginal_witt_packing_witt q e
                           (poly_ring k (As CROSS {t | t < e}))) /\
            !t. t < e
                ==> poly_deg k (VV i t) <=
                    dW * (dW * (dW EXP CARD(As:V->bool) * (dW * 1)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN EXPAND_TAC "VV" THEN
    MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_V_CLASS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_product (poly_ring (k:A ring) ((As:V->bool) CROSS {t | t < e})) Is
      (\i. rh_marginal_witt_packing_sel q e
             (poly_ring k (As CROSS {t | t < e})) n
             ((VV:I->num->((V#num)->num)->A) i))` THEN
  REWRITE_TAC[RING_PRODUCT] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_C_PRODUCT; RH_MARGINAL_WITT_INTERP_C_SEL];
    ALL_TAC] THEN
  X_GEN_TAC `w:V->num->A` THEN DISCH_TAC THEN
  ABBREV_TAC `cw = RESTRICTION ((As:V->bool) CROSS {t | t < e})
                     (\v. (w:V->num->A) (FST v) (SND v))` THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring k ((As:V->bool) CROSS {t | t < e}),k)
                      (\p. poly_evaluate k p (cw:V#num->A))`
  (LABEL_TAC "ev") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`j:V`; `t:num`] THEN STRIP_TAC THEN
    EXPAND_TAC "cw" THEN ASM_SMT_TAC[RESTRICTION; IN_CROSS; RH_MARGINAL_WITT_INTERP_WITT_COEFF];
    ALL_TAC] THEN
  USE_THEN "ev" (fun th -> ASM_SIMP_TAC[RH_MARGINAL_WITT_INTERP_SEL_IN;
    REWRITE_RULE[o_DEF] (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th))]) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`q:num`; `e:num`; `poly_ring (k:A ring) ((As:V->bool) CROSS {t | t < e})`;
    `k:A ring`; `\p. poly_evaluate (k:A ring) p (cw:V#num->A)`; `n:num`;
    `(VV:I->num->((V#num)->num)->A) i`] RH_MARGINAL_WITT_PACKING_MAP_SEL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "VV" THEN EXPAND_TAC "cw" THEN
  MATCH_MP_TAC RH_MARGINAL_WITT_INTERP_V_EVAL THEN ASM_SIMP_TAC[]);;

let RH_MARGINAL_WITT_INTERP_NODES = prove
 (`!q e m (k:A ring) grid enc (As:V->bool).
     rh_marginal_witt_packing_grid q e m k grid enc
     ==> (!y1 y2.
            y1 IN cartesian_product {i | i < m}
                    (\i. cartesian_product As
                           (\j. ring_carrier (integer_mod_ring (q EXP e)))) /\
            y2 IN cartesian_product {i | i < m}
                    (\i. cartesian_product As
                           (\j. ring_carrier (integer_mod_ring (q EXP e)))) /\
            RESTRICTION (As CROSS {t | t < e})
              (\v. rh_marginal_witt_packing_grid_vec m enc y1 (FST v) (SND v)) =
            RESTRICTION (As CROSS {t | t < e})
              (\v. rh_marginal_witt_packing_grid_vec m enc y2 (FST v) (SND v))
            ==> y1 = y2) /\
         IMAGE (\y. RESTRICTION (As CROSS {t | t < e})
                      (\v. rh_marginal_witt_packing_grid_vec m enc y
                             (FST v) (SND v)))
               (cartesian_product {i | i < m}
                  (\i. cartesian_product As
                         (\j. ring_carrier (integer_mod_ring (q EXP e))))) =
         cartesian_product (As CROSS {t | t < e}) (\b. grid)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_marginal_witt_packing_grid; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  ABBREV_TAC `C = cartesian_product {i | i < m}
                    (\i. ring_carrier (integer_mod_ring (q EXP e)))` THEN
  ABBREV_TAC `Y = cartesian_product {i | i < m}
                    (\i. cartesian_product (As:V->bool)
                           (\j. ring_carrier (integer_mod_ring (q EXP e))))` THEN
  SUBGOAL_THEN `!x. x IN C ==> (enc:(num->int)->num->A) x IN
                              ring_carrier(rh_marginal_witt_packing_witt q e k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y j. y IN Y /\ j IN As
          ==> RESTRICTION {i | i < m} (\i. (y:num->V->int) i j) IN C`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Y"; "C"] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y j. y IN Y
          ==> (!i. ~(i < m) ==> (y:num->V->int) i = ARB) /\
              (!i. i < m /\ ~(j IN As) ==> y i j = ARB)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN
    ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                rh_marginal_witt_packing_grid_vec] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j IN As
          ==> RESTRICTION {i | i < m} (\i. (y1:num->V->int) i j) =
              RESTRICTION {i | i < m} (\i. y2 i j)`
    MP_TAC THENL
     [ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_WITT_EXT];
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM; FUN_EQ_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:num->V->int` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; FORALL_PAIR_THM;
      IN_CROSS; IN_ELIM_THM; RESTRICTION; rh_marginal_witt_packing_grid_vec] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `g:V#num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. ?x. j IN As
            ==> x IN C /\
                (enc:(num->int)->num->A) x =
                RESTRICTION {t | t < e} (\t. (g:V#num->A) (j,t))`
  MP_TAC THENL
   [X_GEN_TAC `j:V` THEN ASM_CASES_TAC `(j:V) IN As` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(g:V#num->A) IN
                 cartesian_product ((As:V->bool) CROSS {t | t < e})
                   (\b. grid)` THEN
    ASM_SIMP_TAC[RH_MARGINAL_WITT_INTERP_WITT_IN; IN_CARTESIAN_PRODUCT;
                 RESTRICTION; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `X:V->num->int`)] THEN
  EXISTS_TAC `RESTRICTION {i | i < m}
                (\i. RESTRICTION (As:V->bool) (\j. (X:V->num->int) j i))` THEN
  SUBGOAL_THEN
   `!j. j IN As
        ==> RESTRICTION {i | i < m}
              (\i. RESTRICTION {i | i < m}
                     (\i. RESTRICTION (As:V->bool)
                            (\j. (X:V->num->int) j i)) i j) = X j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:V` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    SUBGOAL_THEN `(X:V->num->int) j IN C` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "C" THEN
    ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `(As:V->bool) CROSS {t | t < e}` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; RESTRICTION;
      rh_marginal_witt_packing_grid_vec];
    ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; IN_CARTESIAN_PRODUCT; RESTRICTION]]);;

let RH_MARGINAL_WITT_INTERP_VEC_IN = prove
 (`!q e m (k:A ring) grid enc (As:V->bool) (y:num->V->int) j.
     rh_marginal_witt_packing_grid q e m k grid enc /\
     y IN cartesian_product {i | i < m}
            (\i. cartesian_product As
                   (\j. ring_carrier (integer_mod_ring (q EXP e)))) /\
     j IN As
     ==> rh_marginal_witt_packing_grid_vec m enc y j IN
         ring_carrier(rh_marginal_witt_packing_witt q e k)`,
  REWRITE_TAC[rh_marginal_witt_packing_grid; rh_marginal_witt_packing_grid_vec] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP; RING_ADDITIVE_GROUP] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION]);;

let RH_MARGINAL_WITT_INTERP_ARITH = prove
 (`!q n d M. 2 <= q /\ M <= q EXP n * d ==> M < q EXP (n + d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LET_TRANS THEN
  EXISTS_TAC `q EXP n * d` THEN ASM_REWRITE_TAC[EXP_ADD; LT_MULT_LCANCEL; EXP_EQ_0] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC LTE_TRANS `2 EXP d` THEN ASM_SMT_TAC[LT_POW2_REFL; EXP_MONO_LE_IMP]);;

let RH_MARGINAL_WITT_PACKING_INTERPOLATION = prove
 (`!q e (k:A ring) (As:V->bool) (Is:I->bool) (L:I->V->int).
        prime q /\ field k /\ FINITE As /\ FINITE Is
        ==> ?c. !n grid enc z.
              rh_marginal_witt_packing_grid q e (n + c) k grid enc /\
              (!j. j IN As
                   ==> z j IN ring_carrier(rh_marginal_witt_packing_witt q e k))
              ==> ?kk. (!y. y IN cartesian_product {i | i < n + c}
                                   (\i. cartesian_product As
                                          (\j. ring_carrier
                                                 (integer_mod_ring (q EXP e))))
                            ==> kk y IN ring_carrier k) /\
                       !a b.
                         (!i. i IN Is
                              ==> a i IN ring_carrier
                                           (rh_marginal_witt_packing_witt q e k) /\
                                  b i IN ring_carrier
                                           (rh_marginal_witt_packing_witt q e k))
                         ==> ring_sum k
                               (cartesian_product {i | i < n + c}
                                  (\i. cartesian_product As
                                         (\j. ring_carrier
                                                (integer_mod_ring (q EXP e)))))
                               (\y. ring_mul k (kk y)
                                      (ring_product k Is
                                         (\i. rh_marginal_witt_packing_sel q e k n
                                                (ring_sub
                                                   (rh_marginal_witt_packing_witt q e k)
                                                   (ring_mul
                                                      (rh_marginal_witt_packing_witt q e k)
                                                      (a i)
                                                      (ring_sum
                                                         (rh_marginal_witt_packing_witt q e k)
                                                         As
                                                         (\j. ring_mul
                                                                (rh_marginal_witt_packing_witt q e k)
                                                                (ring_of_int
                                                                   (rh_marginal_witt_packing_witt q e k)
                                                                   (L i j))
                                                                (rh_marginal_witt_packing_grid_vec
                                                                   (n + c) enc y j))))
                                                   (b i))))) =
                             ring_product k Is
                               (\i. rh_marginal_witt_packing_sel q e k n
                                      (ring_sub (rh_marginal_witt_packing_witt q e k)
                                         (ring_mul (rh_marginal_witt_packing_witt q e k)
                                            (a i)
                                            (ring_sum
                                               (rh_marginal_witt_packing_witt q e k) As
                                               (\j. ring_mul
                                                      (rh_marginal_witt_packing_witt q e k)
                                                      (ring_of_int
                                                         (rh_marginal_witt_packing_witt q e k)
                                                         (L i j))
                                                      (z j))))
                                         (b i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_WITT_INTERP_WITT_DEG_BOUND) THEN
  DISCH_THEN(X_CHOOSE_THEN `dW:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CARD(Is:I->bool) *
              (e * (dW * (dW * (dW EXP CARD(As:V->bool) * (dW * 1)))))` THEN
  ABBREV_TAC `d = CARD(Is:I->bool) *
                  (e * (dW * (dW * (dW EXP CARD(As:V->bool) * (dW * 1)))))` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (grid:A->bool) /\ grid SUBSET ring_carrier k /\
    CARD grid = q EXP (n + d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_marginal_witt_packing_grid]; ALL_TAC] THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "img") o
    SPEC `As:V->bool` o MATCH_MP RH_MARGINAL_WITT_INTERP_NODES) THEN
  EXISTS_TAC
   `\y:num->V->int.
      poly_evaluate k
        (tr_grid_mv_l k ((As:V->bool) CROSS {t | t < e}) grid
           (\b:V#num l:A. l)
           (RESTRICTION (As CROSS {t | t < e})
              (\v. rh_marginal_witt_packing_grid_vec (n + d) enc y
                     (FST v) (SND v))))
        (RESTRICTION (As CROSS {t | t < e})
           (\v. (z:V->num->A) (FST v) (SND v)))` THEN
  REWRITE_TAC[POLY_EVALUATE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_MARGINAL_WITT_INTERP_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:((V#num)->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")))) THEN
  USE_THEN "ev" (fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(As:V->bool) CROSS {t | t < e}`; `grid:A->bool`;
    `\b:V#num l:A. l`; `p:((V#num)->num)->A`;
    `RESTRICTION ((As:V->bool) CROSS {t | t < e})
       (\v. (z:V->num->A) (FST v) (SND v))`]
   TR_GRID_EVAL_MV_L_INTERP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_ARITH; PRIME_GE_2; MONOMIAL_DEG_GE_COORD;
        POLY_MONOMIALS; monomial; MONOMIAL_DEG_LE_POLY_DEG; IN_POLY_RING_CARRIER];
      ASM_SMT_TAC[IN_CROSS; RESTRICTION; RH_MARGINAL_WITT_INTERP_WITT_COEFF]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "img" (SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `y:num->V->int` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; ETA_AX] THEN
  USE_THEN "ev" (MP_TAC o
    SPEC `\j. rh_marginal_witt_packing_grid_vec (n + d)
                (enc:(num->int)->num->A) (y:num->V->int) j`) THEN
  ASM_SMT_TAC[RH_MARGINAL_WITT_INTERP_VEC_IN; RING_MUL_SYM; POLY_EVALUATE]);;

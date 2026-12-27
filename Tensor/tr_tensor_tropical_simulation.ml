(* ========================================================================= *)
(* Simulating a tensor from a supply of objects. Modular closeness (equality *)
(* in strict mode, agreement up to Gaussian integers times 2 ^ p and an      *)
(* error 2 ^ -p in modular mode), rounding of bounded pure kernels to        *)
(* dyadic ones, simulations (a sum of at most 2 ^ h pieces, each realized by *)
(* a bounded restriction of a supplied object), their calculus (pull,        *)
(* products, sums, post-composition, composition, expansion), comparisons    *)
(* of menus (play) at one length, and asymptotic comparisons (run) with      *)
(* exponential bounds.                                                       *)
(*                                                                           *)
(*   tr_tensor_tropical_dyadic k z, _close m p x y, _round_cost J,           *)
(*   _avail A L k TT, _sim m A p h k L TT, _sim_inner J, _play m p h k A     *)
(*   D, _run m p d a b, _exp_bound a, _set_mul A C (pointwise product)       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_tropical_object.ml).            *)
(* - Raw tensors are pairs r = (L,TT) with layout FST r and values SND r;    *)
(*   that r is nonzero is tr_tensor_tropical_raw r (stated where needed;     *)
(*   tr_tensor_tropical_raw_bounded r k implies it). Objects are canonical   *)
(*   representatives; a set of objects is a set A of pairs. Where the        *)
(*   argument decomposes an element of such a set into a raw                 *)
(*   (TR_TENSOR_TROPICAL_PLAY_MUL, _PLAY_MAP, _RUN_MUL) the theorem assumes  *)
(*   that the set is a set of objects (A SUBSET tr_tensor_tropical_obj).     *)
(*   x divides y is                                                          *)
(*   ?z. z IN tr_tensor_tropical_obj /\ y = tr_tensor_tropical_obj_mul x z;  *)
(*   the pointwise product of sets of objects is tr_tensor_tropical_set_mul, *)
(*   the image under the site map f is IMAGE (tr_tensor_tropical_obj_map f), *)
(*   and the unit set is the singleton of tr_tensor_tropical_obj_one.        *)
(* - Gaussian integers are complex numbers with integer real and imaginary   *)
(*   parts: tr_tensor_tropical_dyadic k z says that 2 ^ k z has integer      *)
(*   parts; tr_tensor_tropical_close in modular mode asks such an a.         *)
(*   tr_tensor_tropical_close is defined by cases on the mode                *)
(*   (tr_tensor_tropical_mode_strict, tr_tensor_tropical_mode_mod).          *)
(* - Sites: the statements with products over the sites take a finite        *)
(*   nonempty site set J, containing the supports of the layouts and objects *)
(*   involved; the products over the sites are cproduct J, and               *)
(*   tr_tensor_tropical_round_cost J and tr_tensor_tropical_sim_inner J are  *)
(*   stated with CARD J. This follows the star of                            *)
(*   Tensor/tr_tensor_tropical_object.ml and lets one work with finitely     *)
(*   many sites in an infinite site type.                                    *)
(* - The pieces of tr_tensor_tropical_sim are indexed by a finite set J of   *)
(*   idx (TR_TENSOR_TROPICAL_SIM_INTRO accepts J of any type), their number  *)
(*   is CARD J. The index sets of TR_TENSOR_TROPICAL_CLOSE_SUM, _SIM_SUM,    *)
(*   _NORM_PROD_B and _PERTURB_PROD are finite sets of any type; the sum     *)
(*   over the format of a raw is vsum over the format.                       *)
(* - Statements about tensors range over formats                             *)
(*   (x IN tr_tensor_layout_fmt L, points p of the product format).          *)
(* - For all large n is ?N. !n. N <= n ==> ...; that n DIV k tends to        *)
(*   infinity is !N. ?M. !n. M <= n ==> N <= n DIV k; division of naturals   *)
(*   is DIV.                                                                 *)
(* - The star with two letters is                                            *)
(*   tr_tensor_tropical_raw_star J s (ixnums 2), the star over the site set  *)
(*   J.                                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/complexes.ml";;
needs "Tensor/tr_tensor_tropical_object.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dyadic numbers and closeness.                                             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_dyadic = new_definition
 `tr_tensor_tropical_dyadic k (z:complex) <=>
    integer(Re(Cx(&2) pow k * z)) /\ integer(Im(Cx(&2) pow k * z))`;;

let tr_tensor_tropical_close = define
 `(tr_tensor_tropical_close tr_tensor_tropical_mode_strict p (x:complex) y <=>
     x = y) /\
  (tr_tensor_tropical_close tr_tensor_tropical_mode_mod p x y <=>
     ?a. integer(Re a) /\ integer(Im a) /\
         norm(x - y - Cx(&2) pow p * a) <= inv(tr_tensor_tropical_b p))`;;

let TR_TENSOR_TROPICAL_INV_B_NN = prove
 (`!k. &0 <= inv(tr_tensor_tropical_b k)`,
  ASM_SMT_TAC[REAL_LE_INV; tr_tensor_tropical_b; REAL_POW_LE]);;

let TR_TENSOR_TROPICAL_B_MUL_INV = prove
 (`!k l. tr_tensor_tropical_b k * inv(tr_tensor_tropical_b (l + k)) =
         inv(tr_tensor_tropical_b l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_b; REAL_POW_ADD] THEN
  SUBGOAL_THEN `~(&2 pow k = &0) /\ ~(&2 pow l = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0] THEN REAL_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

let TR_TENSOR_TROPICAL_HALF_B = prove
 (`!k. inv(tr_tensor_tropical_b (k + 1)) + inv(tr_tensor_tropical_b (k + 1)) =
       inv(tr_tensor_tropical_b k)`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_b; REAL_POW_ADD; REAL_POW_1] THEN
  SUBGOAL_THEN `~(&2 pow k = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0] THEN REAL_ARITH_TAC;
    CONV_TAC REAL_FIELD]);;

let TR_TENSOR_TROPICAL_CLOSE_OF_NORM = prove
 (`!p x y. norm(x - y) <= inv(tr_tensor_tropical_b p)
           ==> tr_tensor_tropical_close tr_tensor_tropical_mode_mod p x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_close] THEN
  EXISTS_TAC `Cx(&0)` THEN
  ASM_SMT_TAC[RE_CX; IM_CX; INTEGER_CLOSED; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]);;

let TR_TENSOR_TROPICAL_CLOSE_REFL = prove
 (`!m p x. tr_tensor_tropical_close m p x x`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN
  REWRITE_TAC[tr_tensor_tropical_close] THEN REPEAT GEN_TAC THEN
  EXISTS_TAC `Cx(&0)` THEN
  ASM_SMT_TAC[RE_CX; IM_CX; INTEGER_CLOSED; COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL;
              COMPLEX_NORM_0; TR_TENSOR_TROPICAL_INV_B_NN]);;

let TR_TENSOR_TROPICAL_SIMULATION_GAUSS = prove
 (`!a b:complex.
        (integer(Re a) /\ integer(Im a)) /\ (integer(Re b) /\ integer(Im b))
        ==> (integer(Re(a + b)) /\ integer(Im(a + b))) /\
            (integer(Re(a - b)) /\ integer(Im(a - b))) /\
            (integer(Re(a * b)) /\ integer(Im(a * b)))`,
  SIMP_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; complex_mul; RE; IM;
           INTEGER_CLOSED]);;

let TR_TENSOR_TROPICAL_SIMULATION_GAUSS_CX = prove
 (`!n a:complex. integer(Re a) /\ integer(Im a)
                 ==> integer(Re(Cx(&2) pow n * a)) /\
                     integer(Im(Cx(&2) pow n * a))`,
  SIMP_TAC[GSYM CX_POW; RE_MUL_CX; IM_MUL_CX; INTEGER_CLOSED]);;

let TR_TENSOR_TROPICAL_SIMULATION_MODE_DISTINCT = prove
 (`~(tr_tensor_tropical_mode_mod = tr_tensor_tropical_mode_strict) /\
   ~(tr_tensor_tropical_mode_strict = tr_tensor_tropical_mode_mod)`,
  REWRITE_TAC[distinctness "tr_tensor_tropical_mode"]);;

let TR_TENSOR_TROPICAL_CLOSE_MONO = prove
 (`!m p q x y.
        tr_tensor_tropical_close m q x y /\ p <= q
        ==> tr_tensor_tropical_close m p x y`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_tropical_close; LE_EXISTS;
    TR_TENSOR_TROPICAL_SIMULATION_GAUSS_CX; COMPLEX_MUL_ASSOC; COMPLEX_POW_ADD;
    TR_TENSOR_TROPICAL_B_INV_MONO]);;

let TR_TENSOR_TROPICAL_CLOSE_SUM = prove
 (`!m p k (J:B->bool) f g.
        FINITE J /\ CARD J <= 2 EXP k /\
        (!i. i IN J ==> tr_tensor_tropical_close m (p + k) (f i) (g i))
        ==> tr_tensor_tropical_close m p (vsum J f) (vsum J g)`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN
  REWRITE_TAC[tr_tensor_tropical_close] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:B->complex`) THEN
  EXISTS_TAC `Cx(&2) pow k * vsum (J:B->bool) a` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIMULATION_GAUSS_CX; RE_VSUM; IM_VSUM;
              INTEGER_SUM; COMPLEX_MUL_ASSOC; COMPLEX_POW_ADD; VSUM_SUB;
              VSUM_COMPLEX_LMUL; TR_TENSOR_TROPICAL_B_MUL_INV;
              TR_TENSOR_TROPICAL_NORM_TOTAL_LE; TR_TENSOR_TROPICAL_INV_B_NN]);;

let TR_TENSOR_TROPICAL_CLOSE_TRANS = prove
 (`!m p x y z.
        tr_tensor_tropical_close m (p + 1) x y /\
        tr_tensor_tropical_close m (p + 1) y z
        ==> tr_tensor_tropical_close m p x z`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN
  REWRITE_TAC[tr_tensor_tropical_close] THEN CONJ_TAC THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:complex`)
    (X_CHOOSE_TAC `b:complex`)) THEN
  EXISTS_TAC `Cx(&2) pow 1 * (a + b)` THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SIMULATION_GAUSS_CX;
    TR_TENSOR_TROPICAL_SIMULATION_GAUSS; COMPLEX_MUL_ASSOC;
    GSYM COMPLEX_POW_ADD] THEN
  SUBGOAL_THEN
   `x - z - Cx(&2) pow (p + 1) * (a + b) =
    (x - y - Cx(&2) pow (p + 1) * a) + (y - z - Cx(&2) pow (p + 1) * b)`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_HALF_B; NORM_TRIANGLE_LE]);;

let TR_TENSOR_TROPICAL_CLOSE_MUL = prove
 (`!m p k x y z.
        tr_tensor_tropical_close m (p + k) x y /\
        (m = tr_tensor_tropical_mode_mod
         ==> tr_tensor_tropical_dyadic k z /\ norm z <= tr_tensor_tropical_b k)
        ==> tr_tensor_tropical_close m p (x * z) (y * z)`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN
  REWRITE_TAC[tr_tensor_tropical_close; tr_tensor_tropical_dyadic] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `a:complex`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(Cx(&2) pow k * z) * a` THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SIMULATION_GAUSS] THEN
  SUBGOAL_THEN
   `x * z - y * z - Cx(&2) pow p * (Cx(&2) pow k * z) * a =
    (x - y - Cx(&2) pow (p + k) * a) * z`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_NORM_MUL; TR_TENSOR_TROPICAL_B_MUL_INV; REAL_LE_MUL2;
              NORM_POS_LE]);;

let TR_TENSOR_TROPICAL_CLOSE_MUL_BIT = prove
 (`!m p x y z.
        tr_tensor_tropical_close m p x y /\
        (m = tr_tensor_tropical_mode_mod ==> z = Cx(&0) \/ z = Cx(&1))
        ==> tr_tensor_tropical_close m p (x * z) (y * z)`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN
  ASM_SMT_TAC[tr_tensor_tropical_close; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID;
              TR_TENSOR_TROPICAL_CLOSE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Rounding pure tensors.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_BOUNDED_FACTORS = prove
 (`!(L:(S)layout) Fk k J.
        FINITE J /\ ~(J = {}) /\ tr_tensor_layout_supp L SUBSET J /\
        tr_tensor_layout_pure complex_ring L Fk /\
        (!x. x IN tr_tensor_layout_fmt L ==> norm(Fk x) <= tr_tensor_tropical_b k)
        ==> ?f. (!s. s IN J ==> tr_tensor_layout_at L s (f s)) /\
                (!s x. s IN J /\ x IN tr_tensor_layout_fmt L
                       ==> norm(f s x) <= tr_tensor_tropical_b k) /\
                (!x. x IN tr_tensor_layout_fmt L
                     ==> Fk x = cproduct J (\s. f s x))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==> Fk x = Cx(&0)`
  THENL
   [EXISTS_TAC `\(s:S) (x:idx). Cx(&0)` THEN
    ASM_SIMP_TAC[tr_tensor_layout_at; COMPLEX_NORM_0; TR_TENSOR_TROPICAL_B_NN;
      CPRODUCT_CONST; COMPLEX_POW_ZERO; CARD_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(ISPECL [`complex_ring`; `L:(S)layout`; `Fk:idx->complex`; `J:S->bool`]
    TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY) THEN
  ASM_SIMP_TAC[COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:S->idx->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s:S. ?p. p IN tr_tensor_layout_fmt (L:(S)layout) /\
              !x. x IN tr_tensor_layout_fmt L
                  ==> norm((g:S->idx->complex) s x) <= norm(g s p)`
  MP_TAC THENL
   [X_GEN_TAC `s:S` THEN
    MP_TAC(ISPEC `IMAGE (\x. norm((g:S->idx->complex) s x))
                        (tr_tensor_layout_fmt (L:(S)layout))` SUP_FINITE) THEN
    ASM_SMT_TAC[FINITE_IMAGE; TR_TENSOR_LAYOUT_FINITE; IMAGE_EQ_EMPTY;
      IN_IMAGE];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:S->idx` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `p:S->idx`] TR_TENSOR_LAYOUT_GLUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!s. s IN J ==> &0 < norm((g:S->idx->complex) s z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NORM_NZ; tr_tensor_layout_at; CPRODUCT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((Fk:idx->complex) z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_EQ_0; COMPLEX_NORM_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:S` o GEN_REWRITE_RULE I
    [GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `\(s:S) (x:idx). (if s = a then (Fk:idx->complex) z else Cx(&1)) *
                             ((g:S->idx->complex) s x / g s z)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:S` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:(S)layout`; `s:S`; `(g:S->idx->complex) s`;
      `\w. (if (s:S) = a then (Fk:idx->complex) z else Cx(&1)) *
           (w / (g:S->idx->complex) s z)`] TR_TENSOR_LAYOUT_AT_THEN_APPLY) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(if (s:S) = a then (Fk:idx->complex) z else Cx(&1)) * &1` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; NORM_POS_LE; REAL_LE_LDIV_EQ; COMPLEX_NORM_CX;
                TR_TENSOR_TROPICAL_ONE_LE_B; tr_tensor_layout_at];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SIMP_TAC[ASSUME `FINITE (J:S->bool)`; ASSUME `(a:S) IN J`; CPRODUCT_MUL;
             complex_div; CPRODUCT_INV; CPRODUCT_DELTA] THEN
    SUBGOAL_THEN `cproduct J (\s. (g:S->idx->complex) s x) = Fk x /\
                  cproduct J (\s. g s z) = Fk z`
     (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC[];
        ALL_TAC] THEN
    UNDISCH_TAC `~((Fk:idx->complex) z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

let TR_TENSOR_TROPICAL_NORM_PROD_B = prove
 (`!(s:B->bool) f k.
        FINITE s /\ (!i. i IN s ==> norm(f i) <= tr_tensor_tropical_b k)
        ==> norm(cproduct s f) <= tr_tensor_tropical_b (k * CARD s)`,
  ASM_SMT_TAC[NORM_CPRODUCT; TR_TENSOR_TROPICAL_B_MUL; PRODUCT_CONST; PRODUCT_LE;
    NORM_POS_LE]);;

let TR_TENSOR_TROPICAL_PERTURB_PROD = prove
 (`!(s:B->bool) f g k e.
        FINITE s /\
        (!i. i IN s ==> norm(f i) <= tr_tensor_tropical_b k) /\
        (!i. i IN s ==> norm(g i) <= tr_tensor_tropical_b k) /\
        &0 <= e /\ (!i. i IN s ==> norm(f i - g i) <= e)
        ==> norm(cproduct s f - cproduct s g) <=
            tr_tensor_tropical_b ((k + 1) * CARD s) * e`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; COMPLEX_SUB_REFL; COMPLEX_NORM_0;
    MULT_CLAUSES; TR_TENSOR_TROPICAL_B_ZERO; REAL_MUL_LID; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->complex`; `g:B->complex`; `k:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_b ((k + 1) + (k + 1) * CARD(s:B->bool)) =
    &2 * tr_tensor_tropical_b k * tr_tensor_tropical_b ((k + 1) * CARD s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_tropical_b; REAL_POW_ADD; REAL_POW_1] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_b (k * CARD(s:B->bool)) <=
    tr_tensor_tropical_b k * tr_tensor_tropical_b ((k + 1) * CARD s)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_ADD; TR_TENSOR_TROPICAL_B_MONO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f a * cproduct s f - g a * cproduct s g =
    f (a:B) * (cproduct s f - cproduct s g) + (f a - g a) * cproduct s g`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC NORM_TRIANGLE_LE THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= Y * X * e /\ b <= e * Y * X ==> a + b <= (&2 * Y * X) * e`) THEN
  ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; TR_TENSOR_TROPICAL_NORM_PROD_B]);;

let TR_TENSOR_TROPICAL_EXISTS_DYADIC = prove
 (`!p z. ?w. tr_tensor_tropical_dyadic p w /\
             norm(z - w) <= inv(tr_tensor_tropical_b p)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `u = floor(&2 pow p * Re z + &1 / &2)` THEN
  ABBREV_TAC `v = floor(&2 pow p * Im z + &1 / &2)` THEN
  EXISTS_TAC `complex(u / &2 pow p, v / &2 pow p)` THEN
  SUBGOAL_THEN `&0 < &2 pow p` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_tropical_dyadic; GSYM CX_POW; RE_MUL_CX; IM_MUL_CX; RE; IM;
    REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FLOOR]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(Re(z - complex(u / &2 pow p,v / &2 pow p))) +
    abs(Im(z - complex(u / &2 pow p,v / &2 pow p)))` THEN
  REWRITE_TAC[COMPLEX_NORM_LE_RE_IM; RE_SUB; IM_SUB; RE; IM;
    tr_tensor_tropical_b] THEN
  MP_TAC(SPEC `&2 pow p * Re z + &1 / &2` FLOOR) THEN
  MP_TAC(SPEC `&2 pow p * Im z + &1 / &2` FLOOR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Re z - u / &2 pow p = (&2 pow p * Re z - u) / &2 pow p /\
                Im z - v / &2 pow p = (&2 pow p * Im z - v) / &2 pow p`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NUM; real_div;
    GSYM REAL_ADD_RDISTRIB] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV]);;

let tr_tensor_tropical_round_cost = new_definition
 `tr_tensor_tropical_round_cost (J:S->bool) = 3 + 3 * CARD J`;;

let TR_TENSOR_TROPICAL_SIMULATION_B_LE_INV = prove
 (`!a b c. a + b <= c
           ==> tr_tensor_tropical_b a * inv(tr_tensor_tropical_b c) <=
               inv(tr_tensor_tropical_b b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  REWRITE_TAC[TR_TENSOR_TROPICAL_B_ADD] THEN
  MP_TAC(SPEC `b:num` TR_TENSOR_TROPICAL_B_POS) THEN
  MP_TAC(SPEC `d:num` TR_TENSOR_TROPICAL_ONE_LE_B) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_INV_MUL; REAL_MUL_ASSOC] THEN
  ASM_SMT_TAC[REAL_MUL_RINV; REAL_MUL_LID; REAL_MUL_RID; REAL_LE_LMUL;
              REAL_LE_INV; REAL_INV_LE_1]);;

let TR_TENSOR_TROPICAL_SIMULATION_NORM_ROUND = prove
 (`!x:complex e y b. norm(x) <= b /\ norm(x - y) <= e /\ e <= &1 /\ &1 <= b
                     ==> norm y <= b * &2`,
  NORM_ARITH_TAC);;

let TR_TENSOR_TROPICAL_REALIZES_ROUND_FACTORS = prove
 (`!(r:(S)layout#(idx->complex)) L k TT J.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_layout_supp (FST r) SUBSET J /\
        tr_tensor_layout_supp L SUBSET J /\
        1 <= k /\ tr_tensor_tropical_raw_bounded r k /\
        tr_tensor_tropical_realizes r L k TT
        ==> ?g. (!s. s IN J
                     ==> tr_tensor_layout_at (tr_tensor_layout_prod (FST r) L) s
                           (g s)) /\
                (!s w. s IN J /\
                       w IN tr_tensor_layout_fmt (tr_tensor_layout_prod (FST r) L)
                       ==> tr_tensor_tropical_dyadic
                             (tr_tensor_tropical_round_cost J * k) (g s w)) /\
                (!s w. s IN J /\
                       w IN tr_tensor_layout_fmt (tr_tensor_layout_prod (FST r) L)
                       ==> norm(g s w) <=
                           tr_tensor_tropical_b
                             (tr_tensor_tropical_round_cost J * k)) /\
                (!x. x IN tr_tensor_layout_fmt L
                     ==> tr_tensor_tropical_close tr_tensor_tropical_mode_mod k
                           (TT x)
                           (vsum (tr_tensor_layout_fmt (FST r))
                              (\i. SND r i * cproduct J (\s. g s (ixpair i x)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_realizes] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Fk:idx->complex` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`tr_tensor_layout_prod (FST(r:(S)layout#(idx->complex))) L`;
                 `Fk:idx->complex`; `k:num`; `J:S->bool`]
    TR_TENSOR_TROPICAL_BOUNDED_FACTORS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD];
    DISCH_THEN(X_CHOOSE_THEN `f:S->idx->complex` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `q = tr_tensor_tropical_round_cost (J:S->bool) * k` THEN
  MP_TAC(SPEC `q:num` TR_TENSOR_TROPICAL_EXISTS_DYADIC) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:complex->complex`) THEN
  EXISTS_TAC `\(s:S) (w:idx). (d:complex->complex) (f s w)` THEN
  SUBGOAL_THEN `k + 1 <= q /\
                (k + ((k + 1) + 1) * CARD(J:S->bool)) + (k + k) <= q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_round_cost; LE_EXISTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s w. s IN (J:S->bool) /\
          w IN tr_tensor_layout_fmt
                 (tr_tensor_layout_prod (FST(r:(S)layout#(idx->complex))) L)
          ==> norm((d:complex->complex) ((f:S->idx->complex) s w)) <=
              tr_tensor_tropical_b (k + 1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_ADD; tr_tensor_tropical_b;
                TR_TENSOR_TROPICAL_SIMULATION_NORM_ROUND;
                TR_TENSOR_TROPICAL_ONE_LE_B; REAL_INV_LE_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_THEN_APPLY];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_MONO];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSE_SUM THEN EXISTS_TAC `k:num` THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_raw_bounded]; ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSE_OF_NORM THEN
  ASM_SIMP_TAC[GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL;
    TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  TRANS_TAC REAL_LE_TRANS
   `tr_tensor_tropical_b k *
    (tr_tensor_tropical_b (((k + 1) + 1) * CARD(J:S->bool)) *
     inv(tr_tensor_tropical_b q))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[tr_tensor_tropical_raw_bounded]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_PERTURB_PROD THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_INV_B_NN; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD] THEN
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `tr_tensor_tropical_b k` THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_B_MONO; ARITH_RULE `k <= k + 1`;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_B_ADD;
      TR_TENSOR_TROPICAL_SIMULATION_B_LE_INV]]);;

let TR_TENSOR_TROPICAL_SIMULATION_MODE_CASES = prove
 (`!m. m = tr_tensor_tropical_mode_strict \/ m = tr_tensor_tropical_mode_mod`,
  MATCH_MP_TAC TR_TENSOR_TROPICAL_MODE_INDUCT THEN REWRITE_TAC[]);;

let TR_TENSOR_TROPICAL_SIMULATION_DYADIC_CPRODUCT = prove
 (`!(s:B->bool) f q.
        FINITE s /\ (!i. i IN s ==> tr_tensor_tropical_dyadic q (f i))
        ==> tr_tensor_tropical_dyadic (q * CARD s) (cproduct s f)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; CARD_CLAUSES; MULT_CLAUSES; complex_pow;
           COMPLEX_MUL_LID; tr_tensor_tropical_dyadic; RE_CX; IM_CX;
           INTEGER_CLOSED; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&2) pow (q + q * CARD(s:B->bool)) * (f a * cproduct s f) =
    (Cx(&2) pow q * f (a:B)) * (Cx(&2) pow (q * CARD s) * cproduct s f)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SIMULATION_GAUSS]]);;

let TR_TENSOR_TROPICAL_REALIZES_ROUND_KERNEL = prove
 (`!(r:(S)layout#(idx->complex)) L k TT m J.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_layout_supp (FST r) SUBSET J /\
        tr_tensor_layout_supp L SUBSET J /\
        1 <= k /\ tr_tensor_tropical_raw_bounded r k /\
        tr_tensor_tropical_realizes r L k TT
        ==> ?Fk. tr_tensor_layout_pure complex_ring
                   (tr_tensor_layout_prod (FST r) L) Fk /\
                 (!w. w IN tr_tensor_layout_fmt (tr_tensor_layout_prod (FST r) L)
                      ==> norm(Fk w) <=
                          tr_tensor_tropical_b
                            (tr_tensor_tropical_round_cost J * k * CARD J)) /\
                 (!w. w IN tr_tensor_layout_fmt (tr_tensor_layout_prod (FST r) L) /\
                      m = tr_tensor_tropical_mode_mod
                      ==> tr_tensor_tropical_dyadic
                            (tr_tensor_tropical_round_cost J * k * CARD J)
                            (Fk w)) /\
                 (!x. x IN tr_tensor_layout_fmt L
                      ==> tr_tensor_tropical_close m k (TT x)
                            (vsum (tr_tensor_layout_fmt (FST r))
                               (\i. SND r i * Fk (ixpair i x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `k <= tr_tensor_tropical_round_cost (J:S->bool) * k * CARD J`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_round_cost; LE_1; CARD_EQ_0; LE_MULT2];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_SIMULATION_MODE_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_SIMULATION_MODE_DISTINCT]
  THENL
   [ASM_SMT_TAC[tr_tensor_tropical_realizes; tr_tensor_tropical_close;
                TR_TENSOR_TROPICAL_B_MONO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_REALIZES_ROUND_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:S->idx->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\w. cproduct J (\s. (g:S->idx->complex) s w)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`;
                   `tr_tensor_layout_prod (FST(r:(S)layout#(idx->complex))) L`;
                   `J:S->bool`; `g:S->idx->complex`]
      TR_TENSOR_LAYOUT_PURE_PROD) THEN
    ASM_SIMP_TAC[COMPLEX_RING_PRODUCT] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_PURE; COMPLEX_RING_CLAUSES];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_NORM_PROD_B];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIMULATION_DYADIC_CPRODUCT]]);;

(* ------------------------------------------------------------------------- *)
(* Simulations.                                                              *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_avail = new_definition
 `tr_tensor_tropical_avail (A:(S)layout#(idx->complex)->bool) (L:(S)layout) k
                           (TT:idx->complex) <=>
    ?r. tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw_obj r IN A /\
        tr_tensor_tropical_realizes r L k TT`;;

let tr_tensor_tropical_sim = new_definition
 `tr_tensor_tropical_sim m (A:(S)layout#(idx->complex)->bool) p h k
                         (L:(S)layout) (TT:idx->complex) <=>
    ?(J:idx->bool) G.
      FINITE J /\ CARD J <= 2 EXP h /\
      (!i. i IN J ==> tr_tensor_tropical_avail A L k (G i)) /\
      (!x. x IN tr_tensor_layout_fmt L
           ==> tr_tensor_tropical_close m p (TT x) (vsum J (\i. G i x)))`;;

let TR_TENSOR_TROPICAL_SIMULATION_ENUM = prove
 (`!J:B->bool. FINITE J ==> ?e:idx->B. BIJ e (ixnums (CARD J)) J`,
  ASM_SMT_TAC[CARD_EQ_BIJECTION; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS;
    BIJ; INJ; SURJ]);;

let TR_TENSOR_TROPICAL_SIMULATION_VSUM_BIJ = prove
 (`!(e:idx->B) J' J (f:B->complex).
     BIJ e J' J /\ FINITE J' ==> vsum J f = vsum J' (\i. f (e i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `J = IMAGE (e:idx->B) J'` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let TR_TENSOR_TROPICAL_SIMULATION_RAW_MAP = prove
 (`!(f:S->S') (r:(S)layout#(idx->complex)).
        tr_tensor_tropical_raw (tr_tensor_tropical_raw_map f r) <=>
        tr_tensor_tropical_raw r`,
  REWRITE_TAC[tr_tensor_tropical_raw; tr_tensor_tropical_raw_map;
              TR_TENSOR_LAYOUT_REL_MAP]);;

let TR_TENSOR_TROPICAL_SIM_INTRO = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k L TT (J:B->bool) G.
        FINITE J /\ CARD J <= 2 EXP h /\
        (!i. i IN J ==> tr_tensor_tropical_avail A L k (G i)) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> tr_tensor_tropical_close m p (TT x) (vsum J (\i. G i x)))
        ==> tr_tensor_tropical_sim m A p h k L TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_SIMULATION_ENUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:idx->B`) THEN
  EXISTS_TAC `ixnums (CARD(J:B->bool))` THEN
  EXISTS_TAC `\i:idx. (G:B->idx->complex) (e i)` THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; BIJ; INJ;
    TR_TENSOR_TROPICAL_SIMULATION_VSUM_BIJ]);;

let TR_TENSOR_TROPICAL_AVAIL_SIM = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k L TT.
        tr_tensor_tropical_avail A L k TT
        ==> tr_tensor_tropical_sim m A p h k L TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  EXISTS_TAC `{ixunit}` THEN EXISTS_TAC `\i:idx. (TT:idx->complex)` THEN
  ASM_SMT_TAC[FINITE_SING; CARD_SING; VSUM_SING; TR_TENSOR_TROPICAL_CLOSE_REFL;
              EXP_EQ_0]);;

let TR_TENSOR_TROPICAL_REALIZES_SIM = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k r L TT.
        tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw_obj r IN A /\
        tr_tensor_tropical_realizes r L k TT
        ==> tr_tensor_tropical_sim m A p h k L TT`,
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_AVAIL_SIM; tr_tensor_tropical_avail]);;

let TR_TENSOR_TROPICAL_SIM_CONGR = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k L TT U.
        tr_tensor_tropical_sim m A p h k L TT /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U x)
        ==> tr_tensor_tropical_sim m A p h k L U`,
  ASM_SMT_TAC[tr_tensor_tropical_sim]);;

let TR_TENSOR_TROPICAL_SIM_MONO = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p q h e k l L TT.
        tr_tensor_tropical_sim m A p h k L TT /\ q <= p /\ h <= e /\ k <= l
        ==> tr_tensor_tropical_sim m A q e l L TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `2 EXP h` THEN ASM_REWRITE_TAC[LE_EXP] THEN
    ASM_ARITH_TAC;
    ASM_SMT_TAC[tr_tensor_tropical_avail; TR_TENSOR_TROPICAL_REALIZES_MONO];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSE_MONO]]);;

let TR_TENSOR_TROPICAL_SIM_OF_STRICT = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p q h k L TT.
        tr_tensor_tropical_sim tr_tensor_tropical_mode_strict A q h k L TT
        ==> tr_tensor_tropical_sim m A p h k L TT`,
  ASM_SMT_TAC[tr_tensor_tropical_sim; tr_tensor_tropical_close;
    TR_TENSOR_TROPICAL_CLOSE_REFL]);;

let TR_TENSOR_TROPICAL_SIM_OF_CLOSE = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k L TT U.
        tr_tensor_tropical_sim m A (p + 1) h k L TT /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> tr_tensor_tropical_close m (p + 1) (U x) (TT x))
        ==> tr_tensor_tropical_sim m A p h k L U`,
  ASM_SMT_TAC[tr_tensor_tropical_sim; TR_TENSOR_TROPICAL_CLOSE_TRANS]);;

let TR_TENSOR_TROPICAL_SIM_PULL = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k L TT M f.
        tr_tensor_tropical_sim m A p h k L TT /\ tr_tensor_layout_local M L f
        ==> tr_tensor_tropical_sim m A p h k M (\y. TT (f y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `G:idx->idx->complex`
     STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  EXISTS_TAC `J:idx->bool` THEN
  EXISTS_TAC `\i y. (G:idx->idx->complex) i ((f:idx->idx) y)` THEN
  ASM_SMT_TAC[tr_tensor_tropical_avail; TR_TENSOR_TROPICAL_REALIZES_PULL;
              TR_TENSOR_LAYOUT_LOCAL_IN]);;

let TR_TENSOR_TROPICAL_SIM_ISO = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k r t.
        tr_tensor_tropical_sim m A p h k (FST r) (SND r) /\
        tr_tensor_tropical_raw_obj r = tr_tensor_tropical_raw_obj t
        ==> tr_tensor_tropical_sim m A p h k (FST t) (SND t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_raw_iso (t:(S)layout#(idx->complex)) r` MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_OBJ_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_raw_iso] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_CONGR THEN
  EXISTS_TAC `\y. SND (r:(S)layout#(idx->complex)) ((e:idx->idx) y)` THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_SIM_PULL]);;

(* L' has the format of L: tr_tensor_layout_fmt L' = tr_tensor_layout_fmt L. *)
let TR_TENSOR_TROPICAL_SIM_RELOCATE = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h k L TT (L':(S')layout)
    (A':(S')layout#(idx->complex)->bool).
        tr_tensor_tropical_sim m A p h k L TT /\
        tr_tensor_layout_fmt L' = tr_tensor_layout_fmt L /\
        (!x. x IN A ==> ?f. tr_tensor_layout_map L f = L' /\
                            tr_tensor_tropical_obj_map f x IN A')
        ==> tr_tensor_tropical_sim m A' p h k L' TT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `G:idx->idx->complex`
     STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  ASM_SMT_TAC[tr_tensor_tropical_avail; TR_TENSOR_TROPICAL_SIMULATION_RAW_MAP;
    TR_TENSOR_TROPICAL_RAW_MAP_OBJ; TR_TENSOR_TROPICAL_REALIZES_MAP]);;

let TR_TENSOR_TROPICAL_SIM_PROD = prove
 (`!m (A:(S)layout#(idx->complex)->bool) D p h k L TT r.
        tr_tensor_tropical_sim m A p h k L TT /\ tr_tensor_tropical_raw r /\
        tr_tensor_tropical_obj_allowed (tr_tensor_tropical_raw_obj r) m /\
        (!x. x IN A
             ==> tr_tensor_tropical_obj_mul x (tr_tensor_tropical_raw_obj r) IN D)
        ==> tr_tensor_tropical_sim m D p h k (tr_tensor_layout_prod L (FST r))
              (tr_tensor_tmul complex_ring TT (SND r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `G:idx->idx->complex`
     STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `J:idx->bool` THEN
  EXISTS_TAC `\i. tr_tensor_tmul complex_ring ((G:idx->idx->complex) i)
                    (SND(r:(S)layout#(idx->complex)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!i. i IN J ==> tr_tensor_tropical_avail
                       (A:(S)layout#(idx->complex)->bool) L k
                       ((G:idx->idx->complex) i)` THEN
    DISCH_THEN(MP_TAC o SPEC `i:idx`) THEN
    ASM_REWRITE_TAC[tr_tensor_tropical_avail] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(S)layout#(idx->complex)` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `tr_tensor_tropical_raw_prod (s:(S)layout#(idx->complex)) r` THEN
    ASM_SIMP_TAC[TR_TENSOR_TROPICAL_RAW_PROD_RAW;
                 TR_TENSOR_TROPICAL_RAW_PROD_OBJ] THEN
    MP_TAC(ISPECL [`s:(S)layout#(idx->complex)`;
                   `r:(S)layout#(idx->complex)`; `L:(S)layout`;
                   `FST(r:(S)layout#(idx->complex))`; `k:num`; `0`;
                   `(G:idx->idx->complex) i`;
                   `SND(r:(S)layout#(idx->complex))`]
      TR_TENSOR_TROPICAL_REALIZES_PROD) THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_REALIZES_REFL; ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; COMPLEX_RING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSE_MUL_BIT;
    TR_TENSOR_TROPICAL_OBJ_ALLOWED_OBJ]);;

let TR_TENSOR_TROPICAL_SIMULATION_VSUM_SIGMA = prove
 (`!(J:B->bool) (JJ:B->C->bool) (f:B->C->complex).
        FINITE J /\ (!i. i IN J ==> FINITE(JJ i))
        ==> vsum {i,j | i IN J /\ j IN JJ i} (\ij. f (FST ij) (SND ij)) =
            vsum J (\i. vsum (JJ i) (f i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_VSUM_PRODUCT] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let TR_TENSOR_TROPICAL_SIM_SUM = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p h e k (J:B->bool) L G.
        FINITE J /\ CARD J <= 2 EXP e /\
        (!i. i IN J ==> tr_tensor_tropical_sim m A (p + e) h k L (G i))
        ==> tr_tensor_tropical_sim m A p (e + h) k L (\x. vsum J (\i. G i x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o REWRITE_RULE[tr_tensor_tropical_sim; RIGHT_IMP_EXISTS_THM;
                           SKOLEM_THM]))) THEN
  DISCH_THEN(X_CHOOSE_THEN `JJ:B->idx->bool`
   (X_CHOOSE_THEN `GG:B->idx->idx->complex` ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPECL
   [`m:tr_tensor_tropical_mode`; `A:(S)layout#(idx->complex)->bool`;
    `p:num`; `e + h:num`; `k:num`; `L:(S)layout`;
    `\x. vsum (J:B->bool) (\i. (G:B->idx->complex) i x)`;
    `{i,j | i IN (J:B->bool) /\ j IN (JJ:B->idx->bool) i}`;
    `\ij. (GG:B->idx->idx->complex) (FST ij) (SND ij)`]
   TR_TENSOR_TROPICAL_SIM_INTRO) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[CARD_PRODUCT_DEPENDENT_NSUM] THEN
    TRANS_TAC LE_TRANS `CARD(J:B->bool) * 2 EXP h` THEN ASM_SMT_TAC[NSUM_BOUND;
      EXP_ADD; LE_MULT_RCANCEL];
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      TR_TENSOR_TROPICAL_SIMULATION_VSUM_SIGMA o rand o snd) THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSE_SUM]]);;

let TR_TENSOR_TROPICAL_SIM_POST = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p d l h k L M TT Fk.
        tr_tensor_tropical_sim m A (p + d + l) h k L TT /\
        CARD (tr_tensor_layout_fmt L) <= 2 EXP d /\
        tr_tensor_layout_pure complex_ring (tr_tensor_layout_prod L M) Fk /\
        (!w. w IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
             ==> norm(Fk w) <= tr_tensor_tropical_b l) /\
        (!w. w IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M) /\
             m = tr_tensor_tropical_mode_mod
             ==> tr_tensor_tropical_dyadic l (Fk w))
        ==> tr_tensor_tropical_sim m A p h (d + (k + l)) M
              (\y. vsum (tr_tensor_layout_fmt L) (\x. TT x * Fk (ixpair x y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `G:idx->idx->complex`
     STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `J:idx->bool` THEN
  EXISTS_TAC `\i y. vsum (tr_tensor_layout_fmt (L:(S)layout))
                      (\x. (G:idx->idx->complex) i x *
                           (Fk:idx->complex) (ixpair x y))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!i. i IN J ==> tr_tensor_tropical_avail
                       (A:(S)layout#(idx->complex)->bool) L k
                       ((G:idx->idx->complex) i)` THEN
    DISCH_THEN(MP_TAC o SPEC `i:idx`) THEN
    ASM_REWRITE_TAC[tr_tensor_tropical_avail] THEN
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_REALIZES_POST;
      ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `vsum J (\i. vsum (tr_tensor_layout_fmt (L:(S)layout))
                  (\x. (G:idx->idx->complex) i x *
                       (Fk:idx->complex) (ixpair x y))) =
    vsum (tr_tensor_layout_fmt L) (\x. vsum J (\i. G i x) * Fk (ixpair x y))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`\i x. (G:idx->idx->complex) i x * (Fk:idx->complex) (ixpair x y)`;
      `J:idx->bool`; `tr_tensor_layout_fmt (L:(S)layout)`] VSUM_SWAP) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; VSUM_EQ; VSUM_COMPLEX_RMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSE_SUM THEN EXISTS_TAC `d:num` THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_TROPICAL_CLOSE_MUL; ADD_ASSOC;
              TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]);;

let TR_TENSOR_TROPICAL_SIM_REALIZE = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p q h k r M G J.
        FINITE J /\ ~(J = {}) /\
        tr_tensor_layout_supp (FST r) SUBSET J /\
        tr_tensor_layout_supp M SUBSET J /\
        p + 1 <= q /\ tr_tensor_tropical_raw_bounded r q /\
        tr_tensor_tropical_sim m A
          (q + q + tr_tensor_tropical_round_cost J * q * CARD J) h k
          (FST r) (SND r) /\
        tr_tensor_tropical_realizes r M q G
        ==> tr_tensor_tropical_sim m A p h
              (q + (k + tr_tensor_tropical_round_cost J * q * CARD J)) M G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:(S)layout#(idx->complex)`; `M:(S)layout`; `q:num`;
                 `G:idx->complex`; `m:tr_tensor_tropical_mode`; `J:S->bool`]
    TR_TENSOR_TROPICAL_REALIZES_ROUND_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fk:idx->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_OF_CLOSE THEN
  EXISTS_TAC
   `\y. vsum (tr_tensor_layout_fmt (FST(r:(S)layout#(idx->complex))))
          (\x. SND r x * (Fk:idx->complex) (ixpair x y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `h:num`;
      `q + (k + tr_tensor_tropical_round_cost (J:S->bool) * q * CARD J)`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_POST THEN ASM_SMT_TAC[ETA_AX;
      tr_tensor_tropical_raw_bounded];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSE_MONO]]);;

let tr_tensor_tropical_sim_inner = new_definition
 `tr_tensor_tropical_sim_inner (J:S->bool) =
    2 + tr_tensor_tropical_round_cost J * CARD J`;;

let TR_TENSOR_TROPICAL_SIMULATION_SUPP_ISO = prove
 (`!r s:(S)layout#(idx->complex).
        tr_tensor_tropical_raw_iso r s
        ==> tr_tensor_layout_supp (FST s) = tr_tensor_layout_supp (FST r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_raw_iso] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tr_tensor_layout_supp; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[BIJ; SURJ; TR_TENSOR_LAYOUT_LOCAL_REL_IFF; INJ]);;

let TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ = prove
 (`!r:(S)layout#(idx->complex).
        tr_tensor_layout_supp (FST (tr_tensor_tropical_raw_obj r)) =
        tr_tensor_layout_supp (FST r)`,
  MESON_TAC[TR_TENSOR_TROPICAL_SIMULATION_SUPP_ISO;
            TR_TENSOR_TROPICAL_RAW_ISO_OBJ]);;

let TR_TENSOR_TROPICAL_SIM_COMPOSE = prove
 (`!m (A:(S)layout#(idx->complex)->bool) D p e q h k L TT J.
        FINITE J /\ ~(J = {}) /\ tr_tensor_layout_supp L SUBSET J /\
        (!x. x IN A ==> tr_tensor_layout_supp (FST x) SUBSET J) /\
        tr_tensor_tropical_sim m A (p + 1) e q L TT /\
        p + 1 + e + 1 <= q /\
        (!x. x IN A ==> tr_tensor_tropical_obj_bounded x q) /\
        (!r. tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw_obj r IN A
             ==> tr_tensor_tropical_sim m D (tr_tensor_tropical_sim_inner J * q)
                   h k (FST r) (SND r))
        ==> tr_tensor_tropical_sim m D p (e + h)
              (tr_tensor_tropical_sim_inner J * q + k) L TT`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_sim_inner (J:S->bool) * q =
    q + q + tr_tensor_tropical_round_cost J * q * CARD J`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tr_tensor_tropical_sim_inner] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  UNDISCH_TAC `tr_tensor_tropical_sim m (A:(S)layout#(idx->complex)->bool)
                 (p + 1) e q L TT` THEN
  GEN_REWRITE_TAC LAND_CONV [tr_tensor_tropical_sim] THEN
  DISCH_THEN(X_CHOOSE_THEN `I0:idx->bool` (X_CHOOSE_THEN `G:idx->idx->complex`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_OF_CLOSE THEN
  EXISTS_TAC `\x. vsum (I0:idx->bool) (\i. (G:idx->idx->complex) i x)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!i. i IN I0 ==> tr_tensor_tropical_avail
                      (A:(S)layout#(idx->complex)->bool) L q
                      ((G:idx->idx->complex) i)` THEN
  DISCH_THEN(MP_TAC o SPEC `i:idx`) THEN
  ASM_REWRITE_TAC[tr_tensor_tropical_avail] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(S)layout#(idx->complex)` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`(p + 1) + e`; `h:num`;
    `q + (k + tr_tensor_tropical_round_cost (J:S->bool) * q * CARD J)`] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIM_REALIZE; TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ;
              TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ]);;

let TR_TENSOR_TROPICAL_SIM_EXPAND = prove
 (`!m (A:(S)layout#(idx->complex)->bool) p k r.
        tr_tensor_tropical_raw_bounded r k /\ tr_tensor_tropical_obj_one IN A
        ==> tr_tensor_tropical_sim m A p k k (FST r) (SND r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_sim] THEN
  EXISTS_TAC `tr_tensor_layout_fmt (FST(r:(S)layout#(idx->complex)))` THEN
  EXISTS_TAC `\i x. (if x = i then Cx(&1) else Cx(&0)) *
                    SND(r:(S)layout#(idx->complex)) i` THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_tropical_raw_bounded]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_tropical_avail] THEN
    EXISTS_TAC `tr_tensor_tropical_raw_one:(S)layout#(idx->complex)` THEN
    ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_ONE_RAW;
                    TR_TENSOR_TROPICAL_RAW_ONE_OBJ] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_CONGR THEN
    EXISTS_TAC
     `\x. SND(tr_tensor_tropical_raw_one:(S)layout#(idx->complex))
            ((\x:idx. ixunit) x) *
          (if x = i then Cx(&1) else Cx(&0)) *
          SND(r:(S)layout#(idx->complex)) i` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_LOCAL_MUL THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_CONST; tr_tensor_tropical_raw_one;
          TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING; IN_SING];
        MP_TAC(ISPECL [`complex_ring`; `FST(r:(S)layout#(idx->complex))`;
                       `\x:idx. if x = i then Cx(&1) else Cx(&0)`;
                       `\x:idx. SND(r:(S)layout#(idx->complex)) i`]
          TR_TENSOR_LAYOUT_PURE_MUL) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`complex_ring`; `FST(r:(S)layout#(idx->complex))`;
                         `FST(r:(S)layout#(idx->complex))`;
                         `\x:idx. x`; `\x:idx. (i:idx)`]
            TR_TENSOR_LAYOUT_PURE_EQ) THEN
          ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; TR_TENSOR_LAYOUT_LOCAL_ID;
                       TR_TENSOR_LAYOUT_LOCAL_CONST];
          ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_CONST; COMPLEX_RING_CLAUSES]];
        ASM_SMT_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_NORM_0;
                     TR_TENSOR_TROPICAL_B_NN]];
      REWRITE_TAC[tr_tensor_tropical_raw_one; COMPLEX_MUL_LID]];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `vsum (tr_tensor_layout_fmt (FST(r:(S)layout#(idx->complex))))
        (\i. (if x = i then Cx(&1) else Cx(&0)) * SND r i) =
      vsum (tr_tensor_layout_fmt (FST r))
        (\i. if i = x then SND r x else vec 0)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA; TR_TENSOR_TROPICAL_CLOSE_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* Comparisons of menus.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_set_mul = new_definition
 `tr_tensor_tropical_set_mul (A:(S)layout#(idx->complex)->bool) C =
    {tr_tensor_tropical_obj_mul x z | x IN A /\ z IN C}`;;

let tr_tensor_tropical_play = new_definition
 `tr_tensor_tropical_play m p h k (A:(S)layout#(idx->complex)->bool) D <=>
    !r. tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw_obj r IN A
        ==> tr_tensor_tropical_sim m D p h k (FST r) (SND r)`;;

let TR_TENSOR_TROPICAL_PLAY_MK = prove
 (`!m p h k (A:(S)layout#(idx->complex)->bool) D.
        (!x. x IN A
             ==> ?r. tr_tensor_tropical_raw_obj r = x /\
                     tr_tensor_tropical_sim m D p h k (FST r) (SND r))
        ==> tr_tensor_tropical_play m p h k A D`,
  ASM_SMT_TAC[tr_tensor_tropical_play; TR_TENSOR_TROPICAL_SIM_ISO]);;

let TR_TENSOR_TROPICAL_PLAY_SINGLETON = prove
 (`!m p h k (r:(S)layout#(idx->complex)) D.
        tr_tensor_tropical_sim m D p h k (FST r) (SND r)
        ==> tr_tensor_tropical_play m p h k {tr_tensor_tropical_raw_obj r} D`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_PLAY_MK]);;

let TR_TENSOR_TROPICAL_PLAY_MONO = prove
 (`!m p q h e k l (A:(S)layout#(idx->complex)->bool) D.
        tr_tensor_tropical_play m p h k A D /\ q <= p /\ h <= e /\ k <= l
        ==> tr_tensor_tropical_play m q e l A D`,
  ASM_SMT_TAC[tr_tensor_tropical_play; TR_TENSOR_TROPICAL_SIM_MONO]);;

let TR_TENSOR_TROPICAL_PLAY_OF_SUBSET = prove
 (`!m p h k (A:(S)layout#(idx->complex)->bool) D.
        A SUBSET D ==> tr_tensor_tropical_play m p h k A D`,
  ASM_SMT_TAC[tr_tensor_tropical_play; TR_TENSOR_TROPICAL_REALIZES_SIM;
    TR_TENSOR_TROPICAL_REALIZES_REFL]);;

let TR_TENSOR_TROPICAL_PLAY_OF_DVD = prove
 (`!m p h k l (A:(S)layout#(idx->complex)->bool) D.
        (!x. x IN A ==> tr_tensor_tropical_obj_bounded x k) /\
        (!y. y IN D ==> tr_tensor_tropical_obj_bounded y l) /\
        (!x. x IN A ==> ?y. y IN D /\
                            ?z. z IN tr_tensor_tropical_obj /\
                                y = tr_tensor_tropical_obj_mul x z)
        ==> tr_tensor_tropical_play m p h (k + l) A D`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha")
    (CONJUNCTS_THEN2 (LABEL_TAC "hd") (LABEL_TAC "g"))) THEN
  REWRITE_TAC[tr_tensor_tropical_play] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_MUL_IN; TR_TENSOR_TROPICAL_RAW_OBJ_IN;
    TR_TENSOR_TROPICAL_OBJ_REP; TR_TENSOR_TROPICAL_REALIZES_SIM;
    TR_TENSOR_TROPICAL_REALIZES_OF_DVD; TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ]);;

let TR_TENSOR_TROPICAL_PLAY_MUL = prove
 (`!m p h k (A:(S)layout#(idx->complex)->bool) D C.
        A SUBSET tr_tensor_tropical_obj /\ C SUBSET tr_tensor_tropical_obj /\
        tr_tensor_tropical_play m p h k A D /\
        (!z. z IN C ==> tr_tensor_tropical_obj_allowed z m)
        ==> tr_tensor_tropical_play m p h k (tr_tensor_tropical_set_mul A C)
              (tr_tensor_tropical_set_mul D C)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "play") ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_MK THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
    [tr_tensor_tropical_set_mul] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->complex)) IN tr_tensor_tropical_obj /\
                (z:(S)layout#(idx->complex)) IN tr_tensor_tropical_obj`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_OBJ_REP) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_OBJ_REP) THEN
  EXISTS_TAC `tr_tensor_tropical_raw_prod (x:(S)layout#(idx->complex)) z` THEN
  ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_PROD_OBJ; tr_tensor_tropical_raw_prod] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_PROD THEN
  EXISTS_TAC `D:(S)layout#(idx->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_play];
    ASM_SIMP_TAC[];
    X_GEN_TAC `y:(S)layout#(idx->complex)` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_tropical_set_mul; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_TROPICAL_PLAY_MAP = prove
 (`!m p h k (A:(S)layout#(idx->complex)->bool) D (f:S->S').
        A SUBSET tr_tensor_tropical_obj /\ tr_tensor_tropical_play m p h k A D
        ==> tr_tensor_tropical_play m p h k
              (IMAGE (tr_tensor_tropical_obj_map f) A)
              (IMAGE (tr_tensor_tropical_obj_map f) D)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "play")) THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_MK THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:(S)layout#(idx->complex)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->complex)) IN tr_tensor_tropical_obj`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_OBJ_REP) THEN
  EXISTS_TAC `tr_tensor_tropical_raw_map (f:S->S') x` THEN
  ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_RAW_MAP_OBJ; tr_tensor_tropical_raw_map] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_RELOCATE THEN
  MAP_EVERY EXISTS_TAC [`D:(S)layout#(idx->complex)->bool`;
                        `FST(x:(S)layout#(idx->complex))`] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_play];
    X_GEN_TAC `y:(S)layout#(idx->complex)` THEN DISCH_TAC THEN
    EXISTS_TAC `f:S->S'` THEN REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let TR_TENSOR_TROPICAL_PLAY_RETRACT = prove
 (`!m p h k (f:S->S') (A:(S)layout#(idx->complex)->bool) C D.
        tr_tensor_tropical_play m p h k
          (IMAGE (tr_tensor_tropical_obj_map f) A) C /\
        (!z. z IN C ==> ?g. (!s. g (f s) = s) /\
                            tr_tensor_tropical_obj_map g z IN D)
        ==> tr_tensor_tropical_play m p h k A D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_play] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "play") (LABEL_TAC "move")) THEN
  X_GEN_TAC `r:(S)layout#(idx->complex)` THEN STRIP_TAC THEN
  REMOVE_THEN "play" (MP_TAC o SPEC
    `tr_tensor_tropical_raw_map (f:S->S') (r:(S)layout#(idx->complex))`) THEN
  ASM_REWRITE_TAC[TR_TENSOR_TROPICAL_SIMULATION_RAW_MAP;
                  TR_TENSOR_TROPICAL_RAW_MAP_OBJ] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_tropical_raw_map] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:S'`,`:S`; `:S`,`:S'`]
    TR_TENSOR_TROPICAL_SIM_RELOCATE) THEN
  MAP_EVERY EXISTS_TAC
   [`C:(S')layout#(idx->complex)->bool`;
    `tr_tensor_layout_map (FST(r:(S)layout#(idx->complex))) (f:S->S')`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  X_GEN_TAC `z:(S')layout#(idx->complex)` THEN DISCH_TAC THEN
  REMOVE_THEN "move" (MP_TAC o SPEC `z:(S')layout#(idx->complex)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:S'->S` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:S'->S` THEN
  ASM_REWRITE_TAC[GSYM TR_TENSOR_LAYOUT_MAP_COMP; o_DEF;
                  TR_TENSOR_LAYOUT_MAP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Asymptotic comparisons and exponential bounds.                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_run = new_definition
 `tr_tensor_tropical_run m p d (a:num->(S)layout#(idx->complex)->bool) b <=>
    ?k N. !n. N <= n
              ==> tr_tensor_tropical_play m (p * n) (n DIV d) (k * n) (a n) (b n)`;;

let tr_tensor_tropical_exp_bound = new_definition
 `tr_tensor_tropical_exp_bound (a:num->(S)layout#(idx->complex)->bool) <=>
    ?k N. !n. N <= n
              ==> !x. x IN a n ==> tr_tensor_tropical_obj_bounded x (k * n)`;;

let TR_TENSOR_TROPICAL_RUN_OF_SUBSET = prove
 (`!m p d (a:num->(S)layout#(idx->complex)->bool) b.
        (!n. a n SUBSET b n) ==> tr_tensor_tropical_run m p d a b`,
  ASM_SIMP_TAC[tr_tensor_tropical_run; TR_TENSOR_TROPICAL_PLAY_OF_SUBSET]);;

let TR_TENSOR_TROPICAL_RUN_OF_STRICT = prove
 (`!m p q d (a:num->(S)layout#(idx->complex)->bool) b.
        tr_tensor_tropical_run tr_tensor_tropical_mode_strict q d a b
        ==> tr_tensor_tropical_run m p d a b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_run; tr_tensor_tropical_play] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  MESON_TAC[TR_TENSOR_TROPICAL_SIM_OF_STRICT]);;

let TR_TENSOR_TROPICAL_RUN_UNION = prove
 (`!m p d (a:num->(S)layout#(idx->complex)->bool) b c.
        tr_tensor_tropical_run m p d a c /\ tr_tensor_tropical_run m p d b c
        ==> tr_tensor_tropical_run m p d (\n. a n UNION b n) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_run] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k1:num` (X_CHOOSE_TAC `N1:num`))
   (X_CHOOSE_THEN `k2:num` (X_CHOOSE_TAC `N2:num`))) THEN
  MAP_EVERY EXISTS_TAC [`MAX k1 k2`; `N1 + N2:num`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_play m (p * n) (n DIV d) (MAX k1 k2 * n)
      ((a:num->(S)layout#(idx->complex)->bool) n) (c n) /\
    tr_tensor_tropical_play m (p * n) (n DIV d) (MAX k1 k2 * n) (b n) (c n)`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_PLAY_MONO; LE_MULT_RCANCEL];
    REWRITE_TAC[tr_tensor_tropical_play; IN_UNION] THEN MESON_TAC[]]);;

let TR_TENSOR_TROPICAL_RUN_MUL = prove
 (`!m p d (a:num->(S)layout#(idx->complex)->bool) b c.
        (!n. a n SUBSET tr_tensor_tropical_obj) /\
        (!n. c n SUBSET tr_tensor_tropical_obj) /\
        tr_tensor_tropical_run m p d a b /\
        (!n z. z IN c n ==> tr_tensor_tropical_obj_allowed z m)
        ==> tr_tensor_tropical_run m p d
              (\n. tr_tensor_tropical_set_mul (a n) (c n))
              (\n. tr_tensor_tropical_set_mul (b n) (c n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_run] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_PLAY_MUL]);;

let TR_TENSOR_TROPICAL_RUN_OF_DVD = prove
 (`!m p d (a:num->(S)layout#(idx->complex)->bool) b.
        tr_tensor_tropical_exp_bound a /\ tr_tensor_tropical_exp_bound b /\
        (?N. !n. N <= n
                 ==> !x. x IN a n
                         ==> ?y. y IN b n /\
                                 ?z. z IN tr_tensor_tropical_obj /\
                                     y = tr_tensor_tropical_obj_mul x z)
        ==> tr_tensor_tropical_run m p d a b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_exp_bound; tr_tensor_tropical_run] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N1:num`))
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:num` (X_CHOOSE_TAC `N2:num`))
     (X_CHOOSE_TAC `N3:num`))) THEN
  MAP_EVERY EXISTS_TAC [`k + l:num`; `N1 + N2 + N3:num`] THEN
  ASM_SMT_TAC[RIGHT_ADD_DISTRIB; TR_TENSOR_TROPICAL_PLAY_OF_DVD]);;

let TR_TENSOR_TROPICAL_RUN_EXPAND = prove
 (`!m p d (a:num->(S)layout#(idx->complex)->bool).
        (?N. !n. N <= n
                 ==> !x. x IN a n ==> tr_tensor_tropical_obj_bounded x (n DIV d))
        ==> tr_tensor_tropical_run m p d a (\n. {tr_tensor_tropical_obj_one})`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  REWRITE_TAC[tr_tensor_tropical_run] THEN
  MAP_EVERY EXISTS_TAC [`1`; `N:num`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_play; MULT_CLAUSES] THEN
  X_GEN_TAC `r:(S)layout#(idx->complex)` THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_MONO THEN
  MAP_EVERY EXISTS_TAC [`p * n:num`; `n DIV d`; `n DIV d`] THEN
  ASM_SMT_TAC[DIV_LE; TR_TENSOR_TROPICAL_SIM_EXPAND;
              TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ]);;

let TR_TENSOR_TROPICAL_SIMULATION_DIV2 = prove
 (`!n d. n DIV (d * 2) + n DIV (d * 2) <= n DIV d`,
  ASM_SMT_TAC[DIV_DIV]);;

let TR_TENSOR_TROPICAL_RUN_COMPOSE = prove
 (`!m p d (a:num->(S)layout#(idx->complex)->bool) b c J.
        FINITE J /\ ~(J = {}) /\
        (!n x. x IN a n ==> tr_tensor_layout_supp (FST x) SUBSET J) /\
        (!n x. x IN b n ==> tr_tensor_layout_supp (FST x) SUBSET J) /\
        tr_tensor_tropical_run m (p + 1) (d * 2) a b /\
        tr_tensor_tropical_exp_bound b /\
        (!q. tr_tensor_tropical_run m q (d * 2) b c)
        ==> tr_tensor_tropical_run m p d a c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_run; tr_tensor_tropical_exp_bound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N1:num`))
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:num` (X_CHOOSE_TAC `N2:num`))
     (LABEL_TAC "hi"))))))) THEN
  ABBREV_TAC `q = k + l + p + 3` THEN
  REMOVE_THEN "hi" (MP_TAC o SPEC
    `tr_tensor_tropical_sim_inner (J:S->bool) * q`) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_TAC `N3:num`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_tropical_play]) THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_tropical_sim_inner (J:S->bool) * q + u`;
    `N1 + N2 + N3 + 1`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_play] THEN
  X_GEN_TAC `r:(S)layout#(idx->complex)` THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`p * n:num`; `n DIV (d * 2) + n DIV (d * 2)`;
    `tr_tensor_tropical_sim_inner (J:S->bool) * (q * n) + u * n`] THEN
  REWRITE_TAC[LE_REFL; TR_TENSOR_TROPICAL_SIMULATION_DIV2] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_ASSOC; LE_REFL]]
  THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_SIM_COMPOSE THEN
  EXISTS_TAC `(b:num->(S)layout#(idx->complex)->bool) n` THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ; TR_TENSOR_TROPICAL_SIM_MONO;
    DIV_LE; TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO]);;

let TR_TENSOR_TROPICAL_TENDSTO_DIVIDE = prove
 (`!k. 0 < k ==> !N. ?M. !n. M <= n ==> N <= n DIV k`,
  ASM_SMT_TAC[LE_RDIV_EQ]);;

let TR_TENSOR_TROPICAL_SIMULATION_SAMPLE_LE = prove
 (`!n k. 0 < k /\ 1 <= n DIV k ==> n <= 2 * k * n DIV k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k <= n DIV k * k` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k = 1 * k`] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_RUN_SAMPLE = prove
 (`!m p d k (a:num->(S)layout#(idx->complex)->bool) b.
        tr_tensor_tropical_run m (p * (2 * k)) d a b /\ 0 < k
        ==> tr_tensor_tropical_run m p d (\n. a (n DIV k)) (\n. b (n DIV k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_run] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:num` (X_CHOOSE_TAC `N:num`))
    ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `N * k + k:num`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_MONO THEN
  ASM_SMT_TAC[MULT_ASSOC; LE_MULT_LCANCEL; TR_TENSOR_TROPICAL_SIMULATION_SAMPLE_LE;
    DIV_MONO; DIV_LE; LE_RDIV_EQ]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_SAMPLE = prove
 (`!(a:num->(S)layout#(idx->complex)->bool) k.
        tr_tensor_tropical_exp_bound a /\ 0 < k
        ==> tr_tensor_tropical_exp_bound (\n. a (n DIV k))`,
  REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:num` (X_CHOOSE_TAC `N:num`))
    ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `N * k:num`] THEN
  ASM_SMT_TAC[LE_RDIV_EQ; TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO; LE_MULT_LCANCEL;
              DIV_LE]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_UNION = prove
 (`!(a:num->(S)layout#(idx->complex)->bool) b.
        tr_tensor_tropical_exp_bound a /\ tr_tensor_tropical_exp_bound b
        ==> tr_tensor_tropical_exp_bound (\n. a n UNION b n)`,
  REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k1:num` (X_CHOOSE_TAC `N1:num`))
   (X_CHOOSE_THEN `k2:num` (X_CHOOSE_TAC `N2:num`))) THEN
  MAP_EVERY EXISTS_TAC [`MAX k1 k2`; `N1 + N2:num`] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO; LE_MULT_RCANCEL]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_MUL = prove
 (`!(a:num->(S)layout#(idx->complex)->bool) b.
        tr_tensor_tropical_exp_bound a /\ tr_tensor_tropical_exp_bound b
        ==> tr_tensor_tropical_exp_bound
              (\n. tr_tensor_tropical_set_mul (a n) (b n))`,
  REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k1:num` (X_CHOOSE_TAC `N1:num`))
   (X_CHOOSE_THEN `k2:num` (X_CHOOSE_TAC `N2:num`))) THEN
  MAP_EVERY EXISTS_TAC [`k1 + k2:num`; `N1 + N2:num`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_set_mul; FORALL_IN_GSPEC] THEN
  ASM_SMT_TAC[RIGHT_ADD_DISTRIB; TR_TENSOR_TROPICAL_OBJ_BOUNDED_MUL]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_CONST = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_exp_bound (\n. {x})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP
    TR_TENSOR_TROPICAL_OBJ_EXISTS_BOUNDED) THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `1`] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_OBJ_BOUNDED_MONO; LE_MULT_LCANCEL]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_RAY = prove
 (`!x:(S)layout#(idx->complex).
        x IN tr_tensor_tropical_obj
        ==> tr_tensor_tropical_exp_bound (\n. {tr_tensor_tropical_obj_pow x n})`,
  ASM_SMT_TAC[tr_tensor_tropical_exp_bound; TR_TENSOR_TROPICAL_OBJ_EXISTS_BOUNDED;
    TR_TENSOR_TROPICAL_OBJ_BOUNDED_POW]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_MAP = prove
 (`!(a:num->(S)layout#(idx->complex)->bool) (f:S->S').
        tr_tensor_tropical_exp_bound a
        ==> tr_tensor_tropical_exp_bound
              (\n. IMAGE (tr_tensor_tropical_obj_map f) (a n))`,
  REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN REPEAT GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_SMT_TAC[FORALL_IN_IMAGE; TR_TENSOR_TROPICAL_OBJ_BOUNDED_MAP]);;

let TR_TENSOR_TROPICAL_RUN_POWER_RES = prove
 (`!m p d (r:(S)layout#(idx->complex)) s.
        tr_tensor_tropical_raw r /\ tr_tensor_tropical_raw s /\
        tr_tensor_layout_res complex_ring (FST r) (SND r) (FST s) (SND s)
        ==> tr_tensor_tropical_run m p d
              (\n. {tr_tensor_tropical_obj_pow (tr_tensor_tropical_raw_obj s) n})
              (\n. {tr_tensor_tropical_obj_pow (tr_tensor_tropical_raw_obj r) n})`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:num` o MATCH_MP
    TR_TENSOR_TROPICAL_REALIZES_EXISTS_OF_RES) THEN
  REWRITE_TAC[tr_tensor_tropical_run] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM TR_TENSOR_TROPICAL_RAW_POWER_OBJ] THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_PLAY_SINGLETON THEN
  MATCH_MP_TAC TR_TENSOR_TROPICAL_REALIZES_SIM THEN
  EXISTS_TAC `tr_tensor_tropical_raw_power (r:(S)layout#(idx->complex)) n` THEN
  ASM_SIMP_TAC[IN_SING; TR_TENSOR_TROPICAL_REALIZES_POWER] THEN
  ASM_SMT_TAC[tr_tensor_tropical_raw_power; TR_TENSOR_TROPICAL_RAW_PI_RAW;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_TROPICAL_EXP_BOUND_FROM_STAR = prove
 (`!(a:num->(S)layout#(idx->complex)->bool) s m J.
        FINITE J /\ s IN J /\
        (!n x. x IN a n ==> tr_tensor_layout_supp (FST x) SUBSET J) /\
        tr_tensor_tropical_exp_bound a
        ==> ?k. !p d.
              tr_tensor_tropical_run m p d a
                (\n. {tr_tensor_tropical_obj_pow
                        (tr_tensor_tropical_raw_obj
                           (tr_tensor_tropical_raw_star J s (ixnums 2)))
                        (k * n)})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_exp_bound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:num` (X_CHOOSE_TAC `N:num`)))))
  THEN EXISTS_TAC `k:num` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_run] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_play] THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_RAW_STAR_POW; TR_BASIC_FINITE_IXNUMS;
              TR_TENSOR_TROPICAL_REALIZES_SIM; TR_BASIC_FINITE_IXPOW;
              TR_BASIC_CARD_IXPOW; TR_BASIC_CARD_IXNUMS; CARD_CLAUSES; EXP_EQ_0;
              TR_TENSOR_TROPICAL_OBJ_BOUNDED_OBJ; tr_tensor_tropical_raw_bounded;
              tr_tensor_tropical_raw_star; TR_TENSOR_TROPICAL_RAW_PI_RAW;
              TR_TENSOR_TROPICAL_RAW_EDGE_RAW;
              TR_TENSOR_TROPICAL_REALIZES_FROM_STAR;
              TR_TENSOR_TROPICAL_SIMULATION_SUPP_OBJ]);;

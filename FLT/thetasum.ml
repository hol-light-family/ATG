(* ========================================================================= *)
(* General lemmas on majorants on the adeles of a number field: a lower      *)
(* bound for the product of the norms of the conjugates on the support of a  *)
(* majorant, and the translates of a majorant by a compact set of ideles;    *)
(* with auxiliary lemmas on unordered sums, Schwartz-Bruhat functions,       *)
(* adeles and ideles.                                                        *)
(*                                                                           *)
(* Notation of this header: k a number field, |x|^2 = the sum over the       *)
(* complex embeddings g of k of norm(FST x g) pow 2 for an adele x, a        *)
(* "majorant" = a function h >= 0 on the finite adeles of k with             *)
(* schwartz_bruhat (finite_adele_topology (ring_of_integers k))              *)
(* (\y. Cx(h y)).                                                            *)
(*                                                                           *)
(* The majorants (general lemmas on a number field k; LB, LT):               *)
(* THSM_ADELE_MUL_COMPONENTS                                                 *)
(*     The components of a product of adeles.                                *)
(* THSM_NORM_PRODUCT_LOWER_BOUND                                             *)
(*     For a majorant h there is nu > 0 with nu <= the product over the      *)
(*     embeddings g of norm(g x) for all x <> 0 in k with h <> 0 at the      *)
(*     finite adele of x.                                                    *)
(* THSM_SCHWARTZ_BRUHAT_IDELE_TRANSLATES, _ADELE_TRANSLATES                  *)
(*     For a majorant h and a compact set w of finite ideles (of ideles)     *)
(*     there is a majorant h' with h(x u) <= h' x for all u in w.            *)
(* THSM_IDELE_COMPACT_LOWER_BOUND, THSM_MAJORANT_IDELE_TRANSLATE             *)
(*     On a compact set w of ideles the components at the embeddings are     *)
(*     bounded below by some e > 0; so exp(--c0 * |x u|^2) * h(SND(x u)) <=  *)
(*     exp(--c1 * |x|^2) * h'(SND x) for u in w, with c1 = c0 * e pow 2.     *)
(* Auxiliary general lemmas (the first sections of the file):                *)
(* THSM_USUM_NORM_BOUNDS (the sum of the norms bounds the partial sums and   *)
(* the sum); THSM_SCHWARTZ_BRUHAT_BOUNDED,                                   *)
(* THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES; THSM_FRACTIONAL_IDEAL_DENOMINATOR    *)
(* (a corollary of a theorem of ANT/fractional_ideals.ml);                   *)
(* THSM_IDELE_NORM_1 (the norm of the idele 1); THSM_PRODUCT_INV_POW_LOWER   *)
(* (a lower bound for a finite product of inverse powers). That the product  *)
(* of the norms of the conjugates of a nonzero algebraic integer is at least *)
(* 1 (LB) is a theorem of ANT/infinite_places.ml.                            *)
(*                                                                           *)
(* Route. LB: a majorant vanishes at the finite adele of x unless d x is an  *)
(* algebraic integer, for one d <> 0                                         *)
(* (FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR, FLT/adelicpoisson.ml), and the *)
(* product over the embeddings of norm(g(d x)) is at least 1 (the ideal      *)
(* norm). LT: h' x = the supremum of h(x u) over u in w, by a general lemma  *)
(* on a continuous action with a continuous inverse                          *)
(* (THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES).                                    *)
(*                                                                           *)
(* Loading: the needs lines below in this order (thetadatum.ml last); the    *)
(* file sets its numeral priorities and restores the interface at its end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 60 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetasum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/adelicpoissonsb.ml";;
type_invention_error := false;;
needs "FLT/automorphic.ml";;
needs "Algebra/linear_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adelicgl2.ml";;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := thetasum_saved_tie;;

let thetasum_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: unordered sums.                                           *)
(* ------------------------------------------------------------------------- *)

let THSM_USUM_NORM_BOUNDS = prove
 (`!(s:A->bool) (f:A->real^N).
      family_summable s f
      ==> (!t. FINITE t /\ t SUBSET s
               ==> sum t (\x. norm(f x)) <=
                   norm(family_sum s (\x. Cx(norm(f x))))) /\
          norm(family_sum s f) <= norm(family_sum s (\x. Cx(norm(f x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC USUM_NORM_LE THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `family_summable s (\x:A. Cx(norm((f:A->real^N) x)))` MP_TAC
  THENL
   [UNDISCH_TAC `family_summable s (f:A->real^N)` THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_NORM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_USUM) THEN
  ABBREV_TAC `l = family_sum s (\x:A. Cx(norm((f:A->real^N) x)))` THEN
  REWRITE_TAC[family_sums] THEN DISCH_TAC THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `sum t (\x:A. norm((f:A->real^N) x)) - norm(l:complex)`) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0 UNION t:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION; VSUM_CX;
    REAL_NOT_LT] THEN TRANS_TAC REAL_LE_TRANS `sum (t0 UNION t) (\x:A.
    norm((f:A->real^N) x)) - norm(l:complex)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_UNION; NORM_POS_LE];
    REWRITE_TAC[dist] THEN
    MATCH_MP_TAC(NORM_ARITH
     `s <= norm(x:complex) ==> s - norm l <= norm(x - l)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Schwartz-Bruhat functions on a topological space.         *)
(* ------------------------------------------------------------------------- *)

let THSM_SCHWARTZ_BRUHAT_BOUNDED = prove
 (`!(top:A topology) (h:A->complex).
     schwartz_bruhat top h ==> ?b. !x. x IN topspace top ==> norm(h x) <= b`,
  MATCH_ACCEPT_TAC
   ADELIC_PURE_TENSOR_PRINCIPAL_SUMMABLE_APS_SCHWARTZ_BRUHAT_BOUNDED);;

let THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES = prove
 (`!(top:A topology) (topw:B topology) (mu:A->B->A) (nu:A->B->A) w
    (h:A->real).
      hausdorff_space top /\ compact_in topw w /\
      continuous_map (prod_topology top topw,top) (\p. mu (FST p) (SND p)) /\
      continuous_map (prod_topology top topw,top) (\p. nu (FST p) (SND p)) /\
      (!x u. x IN topspace top /\ u IN topspace topw ==> nu (mu x u) u = x) /\
      (!y. &0 <= h y) /\ schwartz_bruhat top (\y. Cx(h y))
      ==> ?h'. (!y. &0 <= h' y) /\ schwartz_bruhat top (\y. Cx(h' y)) /\
               !x u. x IN topspace top /\ u IN w ==> h(mu x u) <= h' x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `w:B->bool = {}` THENL
   [EXISTS_TAC `(\y. &0):A->real` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL; SCHWARTZ_BRUHAT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET topspace topw` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x u. x IN topspace top /\ u IN w
          ==> (mu:A->B->A) x u IN topspace top`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`prod_topology (top:A topology) (topw:B topology)`; `top:A topology`;
      `\p:A#B. (mu:A->B->A) (FST p) (SND p)`]
     CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PROD_TOPOLOGY;
                    FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `\y:A. Cx(h y)`]
    THSM_SCHWARTZ_BRUHAT_BOUNDED) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  SUBGOAL_THEN
   `!x u. x IN topspace top /\ u IN w
          ==> (h:A->real)((mu:A->B->A) x u) <= b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h' = \x:A. if x IN topspace top
               then sup (IMAGE (\u:B. (h:A->real)((mu:A->B->A) x u)) w)
               else &0` THEN
  SUBGOAL_THEN
   `!x. x IN topspace top
        ==> (!u. u IN w ==> (h:A->real)((mu:A->B->A) x u) <= h' x) /\
            (!c. (!u. u IN w ==> h(mu x u) <= c) ==> h' x <= c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "h'" THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `IMAGE (\u:B. (h:A->real)((mu:A->B->A) x u)) w` SUP) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL [EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. &0 <= h' y` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0. x0 IN topspace top
         ==> ?a. open_in top a /\ x0 IN a /\
                 !x u. x IN a /\ u IN w
                       ==> (h:A->real)((mu:A->B->A) x u) = h(mu x0 u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x0:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!u. u IN w
          ==> ?a v. open_in top a /\ open_in topw v /\ x0 IN a /\ u IN v /\
                    !x u'. x IN a /\ u' IN v
                           ==> (h:A->real)((mu:A->B->A) x u') = h(mu x0 u)`
    MP_TAC THENL
     [X_GEN_TAC `u:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\p:A#B. (mu:A->B->A) (FST p) (SND p)`;
        `prod_topology (top:A topology) (topw:B topology)`;
        `top:A topology`;
        `{y:A | y IN topspace top /\
                Cx(h y) IN {Cx(h((mu:A->B->A) x0 u))}}`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[schwartz_bruhat];
        ALL_TAC] THEN
      REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
      DISCH_THEN(MP_TAC o SPECL [`x0:A`; `u:B`]) THEN
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; IN_SING;
                  CX_INJ] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A->bool` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B->bool` THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
     [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`af:B->A->bool`; `vf:B->B->bool`] THEN DISCH_TAC THEN
    UNDISCH_TAC `compact_in topw (w:B->bool)` THEN REWRITE_TAC[compact_in] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (vf:B->B->bool) w` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FORALL_IN_IMAGE; SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[TAUT `a /\ b /\ c <=> (a /\ b) /\ c`] THEN
    REWRITE_TAC[FINITE_SUBSET_IMAGE; LEFT_AND_EXISTS_THM;
                LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`vv:(B->bool)->bool`; `w0:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    EXISTS_TAC `INTERS (IMAGE (af:B->A->bool) w0)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTERS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[IN_INTERS; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_INTERS; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `h':A->real` THEN ASM_SIMP_TAC[schwartz_bruhat] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x0:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x0:A` o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN topspace top` ASSUME_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h':A->real) x = h' x0` (fun th -> ASM_REWRITE_TAC[th]) THEN
    EXPAND_TAC "h'" THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!u:B. u IN w ==> (f:B->real) u = g u)
      ==> IMAGE f w = IMAGE g w`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kk = top closure_of {y:A | y IN topspace top /\ ~(Cx(h y) = Cx(&0))}` THEN
  ABBREV_TAC
   `kc = IMAGE (\p:A#B. (nu:A->B->A) (FST p) (SND p)) (kk CROSS w)` THEN
  SUBGOAL_THEN `compact_in top (kc:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_COMPACT_IN; COMPACT_IN_CROSS; schwartz_bruhat];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `kc:A->bool` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN; SUBSET; IN_ELIM_THM; CX_INJ] THEN
  X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?u:B. u IN w /\ ~((h:A->real)((mu:A->B->A) x u) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "kc" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC [`(mu:A->B->A) x u`; `u:B`] THEN
  ASM_SMT_TAC[CLOSURE_OF_SUBSET; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: a number field; the components of adeles and ideles.      *)
(* ------------------------------------------------------------------------- *)

let THSM_PRODUCT_INV_POW_LOWER = prove
 (`!(s:(A->real)->bool) x r n.
      FINITE s /\ (!v. v IN s ==> &0 <= v x /\ v x <= r)
      ==> inv((&1 + r) pow (n * CARD s))
          <= product s (\v. inv((&1 + v x) pow n))`,
  ASM_SMT_TAC[REAL_POW_POW; REAL_INV_POW; PRODUCT_CONST; PRODUCT_LE;
    REAL_LE_INV_EQ; REAL_POW_LE; REAL_POW_LE2; REAL_LE_INV2]);;

let THSM_FRACTIONAL_IDEAL_DENOMINATOR = prove
 (`!(k:A ring) d.
      number_field k /\ d IN ring_carrier(ring_of_integers k) /\
      ~(d = ring_0 k)
      ==> fractional_ideal (ring_of_integers k,k) I
            {x | x IN ring_carrier k /\
                 ring_mul k d x IN ring_carrier(ring_of_integers k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `d:A`]
    FRACTIONAL_IDEAL_WITH_DENOMINATOR) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; RING_OF_INTEGERS; I_THM;
               IMAGE_I]);;

let THSM_ADELE_MUL_COMPONENTS = prove
 (`!(k:A ring) x u.
     (!e. e IN complex_embeddings k
          ==> FST(ring_mul (adele_ring k) x u) e = FST x e * FST u e) /\
     SND(ring_mul (adele_ring k) x u) =
     ring_mul (finite_adele_ring (ring_of_integers k)) (SND x) (SND u)`,
  SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; INFINITE_ADELE_RING;
    RESTRICTION]);;

let THSM_IDELE_NORM_1 = prove
 (`!k:A ring. number_field k ==> idele_norm k (ring_1(adele_ring k)) = &1`,
  MATCH_ACCEPT_TAC ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_IDELE_NORM_1);;

let THSM_IDELE_COMPACT_LOWER_BOUND = prove
 (`!(k:A ring) w.
      number_field k /\ compact_in (idele_topology k) w
      ==> ?e. &0 < e /\
              !u g. u IN w /\ g IN complex_embeddings k
                    ==> e <= norm(FST u g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (k:A ring)
        ==> ?e. &0 < e /\
                !u:adele.
                    u IN w ==> e <= norm(FST u g)`
  MP_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `w:adele->bool = {}` THENL
     [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
      ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (\u:adele. norm(FST u (g:A->complex))) w`
     REAL_COMPACT_ATTAINS_INF) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; real_compact_def; EXISTS_IN_IMAGE;
                    FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      SUBGOAL_THEN `(\u:adele. FST u (g:A->complex)) = (\z. z g) o FST`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; idele_topology; CONTINUOUS_MAP_FST;
        infinite_idele_topology; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
        CONTINUOUS_MAP_INFINITE_ADELE_EVAL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:adele` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `norm(FST (u0:adele) (g:A->complex))` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    MATCH_MP_TAC IDELE_FST_COMPONENT_NONZERO THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[LOWER_BOUND_FINITE_SET_REAL_POS; FINITE_COMPLEX_EMBEDDINGS]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: majorants and their translates by ideles (LB, LT).        *)
(* ------------------------------------------------------------------------- *)

let THSM_NORM_PRODUCT_LOWER_BOUND = prove
 (`!(k:A ring) h.
      number_field k /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y))
      ==> ?nu. &0 < nu /\
               !x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                   ~(h(finite_adele_map (ring_of_integers k,k) I x) = &0)
                   ==> nu <= product (complex_embeddings k) (\g. norm(g x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\y:finite_adele. Cx(h y)`]
   FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[schwartz_bruhat];
    REWRITE_TAC[CX_INJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `pd = product (complex_embeddings k) (\g:A->complex. norm(g(d:A)))` THEN
  SUBGOAL_THEN `&1 <= pd` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_NORM_PRODUCT_GE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pd` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `inv pd` THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k d x:A`]
    RING_OF_INTEGERS_NORM_PRODUCT_GE_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings k)
            (\g:A->complex. norm(g(ring_mul k d x:A))) =
    pd * product (complex_embeddings k) (\g. norm(g x))`
  SUBST1_TAC THENL
   [EXPAND_TAC "pd" THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    ASM_SMT_TAC[COMPLEX_NORM_MUL; RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ]);;

let THSM_SCHWARTZ_BRUHAT_IDELE_TRANSLATES = prove
 (`!(k:A ring) h wf.
      number_field k /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y)) /\
      compact_in (finite_idele_topology (ring_of_integers k)) wf
      ==> ?h'. (!y. &0 <= h' y) /\
               schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                               (\y. Cx(h' y)) /\
               !x u. x IN ring_carrier
                            (finite_adele_ring (ring_of_integers k)) /\
                     u IN wf
                     ==> h(ring_mul (finite_adele_ring (ring_of_integers k))
                                    x u) <= h' x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL
   [`finite_adele_topology (ring_of_integers (k:A ring))`;
    `finite_idele_topology (ring_of_integers (k:A ring))`;
    `\x u. ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) x u`;
    `\x u. ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) x
             (ring_inv (finite_adele_ring (ring_of_integers k)) u)`;
    `wf:finite_adele->bool`; `h:finite_adele->real`]
   THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES) THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
               TOPSPACE_FINITE_ADELE_TOPOLOGY;
               TOPSPACE_FINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (prod_topology (finite_adele_topology (ring_of_integers (k:A ring)))
                    (finite_idele_topology (ring_of_integers k)),
      finite_idele_topology (ring_of_integers k)) SND /\
    continuous_map
     (finite_idele_topology (ring_of_integers (k:A ring)),
      finite_adele_topology (ring_of_integers k)) (\x. x) /\
    continuous_map
     (finite_idele_topology (ring_of_integers (k:A ring)),
      finite_idele_topology (ring_of_integers k))
     (ring_inv (finite_adele_ring (ring_of_integers k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_FINITE_IDELE_INCLUSION;
     TOPOLOGICAL_GROUP_FINITE_IDELES; topological_group; UNIT_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_RING_MUL; TOPOLOGICAL_RING_FINITE_ADELE_RING;
     CONTINUOUS_MAP_FST; o_DEF; ETA_AX; CONTINUOUS_MAP_COMPOSE];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_SMT_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; CONTINUOUS_MAP_FST; o_DEF;
      CONTINUOUS_MAP_COMPOSE];
    ASM_SMT_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
      RING_MUL_RID]]);;

let THSM_SCHWARTZ_BRUHAT_ADELE_TRANSLATES = prove
 (`!(k:A ring) h w.
      number_field k /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y)) /\
      compact_in (idele_topology k) w
      ==> ?h'. (!y. &0 <= h' y) /\
               schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                               (\y. Cx(h' y)) /\
               !x u. x IN ring_carrier(adele_ring k) /\ u IN w
                     ==> h(SND(ring_mul (adele_ring k) x u)) <= h'(SND x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:finite_adele->real`; `IMAGE SND (w:adele->bool)`]
   THSM_SCHWARTZ_BRUHAT_IDELE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IMAGE_COMPACT_IN; idele_topology; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC[THSM_ADELE_MUL_COMPONENTS; adele_ring; PROD_RING;
    IN_CROSS; FUN_IN_IMAGE]);;

let THSM_MAJORANT_IDELE_TRANSLATE = prove
 (`!(k:A ring) c0 h w.
      number_field k /\ &0 < c0 /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y)) /\
      compact_in (idele_topology k) w
      ==> ?c1 h'.
            &0 < c1 /\ (!y. &0 <= h' y) /\
            schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                            (\y. Cx(h' y)) /\
            !x u. x IN ring_carrier(adele_ring k) /\ u IN w
                  ==> exp(--c0 * sum (complex_embeddings k)
                           (\g. norm(FST(ring_mul (adele_ring k) x u) g)
                                pow 2)) *
                      h(SND(ring_mul (adele_ring k) x u))
                      <= exp(--c1 * sum (complex_embeddings k)
                                        (\g. norm(FST x g) pow 2)) *
                         h'(SND x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_SCHWARTZ_BRUHAT_ADELE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':finite_adele->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL THSM_IDELE_COMPACT_LOWER_BOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`c0 * e pow 2`; `h':finite_adele->real`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE;
    REAL_ARITH `--c * s <= --(c * e) * s' <=> c * (e * s') <= c * s`] THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_LE; FINITE_COMPLEX_EMBEDDINGS;
    THSM_ADELE_MUL_COMPONENTS; COMPLEX_NORM_MUL; REAL_POW_MUL; REAL_LE_LMUL;
      REAL_LE_POW_2; REAL_POW_LE2]);;

the_interface := thetasum_saved_interface;;

(* ========================================================================= *)
(* One test, restoring and pricing (end of section 12.1 of the abc paper).   *)
(* The test kernels are abc_cost_restore_feed (input packet sections at A)   *)
(* and abc_cost_restore_read_kernel (the restoring decoder at T,             *)
(* postcomposed with the distinguished probe); either test error is a        *)
(* restriction (ABC_COST_RESTORE_ROUTE_RES) of the stacked tail of           *)
(* ABC_COST_TAIL_SPEC tensored with three wires, which gives the error bound *)
(* of ABC_COST_TEST_SPEC.                                                    *)
(*                                                                           *)
(*   ABC_COST_TEST_SPEC      the statement of ABC/abc_cost_restore_spec.ml   *)
(*                                                                           *)
(* Encoding: as in ABC/abc_cost_restore_spec.ml and                          *)
(* ABC/abc_cost_tail_spec.ml; the theorem holds for every type A of number   *)
(* fields. The price of the stacked tail is not a hypothesis: it is the      *)
(* theorem ABC_COST_TAIL_SPEC of ABC/abc_cost_tail_result.ml, cited in the   *)
(* proof of ABC_COST_RESTORE_RESULT_CHEAP_ERROR; this file therefore also    *)
(* needs that file.                                                          *)
(* - Internal lemmas: ABC_COST_RESTORE_RESULT_IS_STACK (the reduced stacks   *)
(*   are stacks) and ABC_COST_RESTORE_RESULT_CHEAP_ERROR (the general error  *)
(*   bound); the error bound is stated for any tensor E equal to the test    *)
(*   error on the format of the test layout (for the old stack the ideal     *)
(*   output is zero, and E is the activation itself).                        *)
(* - Other internal lemmas (prefix ABC_COST_RESTORE_RESULT_): _ROUTE_CHEAP   *)
(*   (cheapness of an array passes to the routed array, through three wires  *)
(*   and ABC_COST_RESTORE_ROUTE_RES, for any formats), _ROBUST_CONGR         *)
(*   (abc_cost_restore_robust only reads the probes on the rows and          *)
(*   columns), _ROBUST_ZERO (zero probes are restored by every decoder),     *)
(*   _FORALL_CP (from all words with letters in a set to the cartesian       *)
(*   power), _KRONECKER_CONGR, _AT (locality of the two kernels on the stack *)
(*   layout), _LAYOUT_FMT, _LAYOUT_FINITE, and integrality and finiteness    *)
(*   helpers (several are the lemmas at the end of ABC/abc_cost_stack.ml     *)
(*   under the names of this file). ABC_COST_RESTORE_RESULT_CHEAP_CONGR      *)
(*   (congruence plus monotonicity of an upper price) stands at the end of   *)
(*   ABC/abc_cost_upper_basic.ml.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_cost_restore_spec.ml";;
needs "ABC/abc_cost_restore_test.ml";;
needs "ABC/abc_cost_tail_result.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: finiteness, integrality, congruence of                   *)
(* abc_cost_restore_robust.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_RESTORE_RESULT_FINITE = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> FINITE (abc_cost_data_d d) /\ ~(abc_cost_data_d d = {}) /\
            FINITE (abc_cost_data_minus_set d) /\
            ~(abc_cost_data_minus_set d = {}) /\
            FINITE (abc_cost_data_plus_set d) /\
            ~(abc_cost_data_plus_set d = {}) /\
            FINITE (abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d)) /\
            ~(abc_loose_probe_data_row
                (abc_cost_data_to_loose_probe_data d) = {}) /\
            FINITE (abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)) /\
            ~(abc_loose_probe_data_col
                (abc_cost_data_to_loose_probe_data d) = {}) /\
            FINITE (abc_loose_probe_data_alt
                      (abc_cost_data_to_loose_probe_data d)) /\
            abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d) IN
            abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
            (!x. x IN abc_cost_data_d d
                 ==> abc_cost_data_minus d x IN abc_cost_data_minus_set d /\
                     abc_cost_data_plus d x IN abc_cost_data_plus_set d)`,
  ASM_SMT_TAC[abc_cost_data; abc_loose_probe_data; abc_transport_even_fibers]);;

let ABC_COST_RESTORE_RESULT_IXPROD_RULE =
  let rec rule th =
    try let th1 = MATCH_MP TR_BASIC_IXPROD_FST_SND th in
        let ths = CONJUNCTS th1 in
        th :: (rule (el 0 ths) @ rule (el 1 ths))
    with Failure _ -> [th] in
  rule;;

let ABC_COST_RESTORE_RESULT_PROBE_INTEGRAL = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i l r c.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\
        l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
        c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
        ==> abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d)
              i l r c IN ring_carrier (ring_of_integers k)`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_PROBE_INTEGRAL);;

let ABC_COST_RESTORE_RESULT_OLD_BLOCKS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) j.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d
        ==> abc_cost_data_blocks k sc d (abc_cost_data_old k d j)`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_OLD_BLOCKS);;

let ABC_COST_RESTORE_RESULT_SPIKE_BLOCKS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) t.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        t < abc_scale_big_n sc
        ==> abc_cost_data_blocks k sc d
              (abc_cost_data_spike k d t
                 (abc_loose_probe_data_probe
                    (abc_cost_data_to_loose_probe_data d) t
                    (abc_loose_probe_data_first
                       (abc_cost_data_to_loose_probe_data d))))`,
  ASM_SIMP_TAC[ABC_COST_STACK_BOUND_INTERFACE_SPIKE_BLOCKS;
    ABC_COST_STACK_BOUND_INTERFACE_PROBE_INTEGRAL;
    ABC_COST_STACK_BOUND_INTERFACE_FIRST_IN_ALT]);;

let ABC_COST_RESTORE_RESULT_BETA = prove
 (`!sc. abc_scale sc ==> &0 <= abc_scale_beta sc`,
  ASM_SMT_TAC[abc_scale; abc_scale_beta; REAL_LE_DIV; REAL_POW_LE]);;

let ABC_COST_RESTORE_RESULT_RLOG = prove
 (`!X:idx->bool. FINITE X /\ ~(X = {})
                 ==> lib_rlog(&(CARD X)) = log(&(CARD X))`,
  ASM_SMT_TAC[lib_rlog; CARD_EQ_0]);;

let ABC_COST_RESTORE_RESULT_IXPOW = prove
 (`!X n. FINITE X /\ ~(X = {}) ==> FINITE (ixpow X n) /\ ~(ixpow X n = {})`,
  SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_IXPOW_EQ_EMPTY]);;

let ABC_COST_RESTORE_RESULT_WIRE_CARRIER = prove
 (`!(r:A ring) z. tr_tensor_wire r z IN ring_carrier r`,
  ASM_SMT_TAC[tr_tensor_wire; RING_0; RING_1]);;

let ABC_COST_RESTORE_RESULT_TMUL_CARRIER = prove
 (`!(r:A ring) (L:(S)layout) M TT U.
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier r) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier r)
        ==> !z. z IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
                ==> tr_tensor_tmul r TT U z IN ring_carrier r`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; tr_tensor_tmul; RING_MUL;
    TR_BASIC_IXPROD_FST_SND]);;

let ABC_COST_RESTORE_RESULT_TAIL_CARRIER = prove
 (`!(r:A ring) n vs bs beta m l R f g labs D z.
        z IN abc_cost_tail_idx n labs D bs vs
        ==> abc_cost_tail_tensor r n vs bs beta m l R f g z IN ring_carrier r`,
  REWRITE_TAC[abc_cost_tail_idx] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o ABC_COST_RESTORE_RESULT_IXPROD_RULE) THEN
  REWRITE_TAC[abc_cost_tail_tensor] THEN MATCH_MP_TAC RING_MUL THEN
  REWRITE_TAC[RING_PRODUCT] THEN MATCH_MP_TAC RMATRIX_ENTRY THEN
  ASM_SMT_TAC[abc_cost_tail; RMATRIX_SUM; ABC_COST_TAIL_WORD]);;

let ABC_COST_RESTORE_RESULT_KRONECKER_CONGR = prove
 (`!(r:A ring) (s1:K1->bool) (t1:L1->bool) (s2:K2->bool) (t2:L2->bool)
    a b b'.
        (!x y. x IN s2 /\ y IN t2 ==> b x y = b' x y)
        ==> tr_matrix_kronecker r s1 t1 s2 t2 a b =
            tr_matrix_kronecker r s1 t1 s2 t2 a b'`,
  ASM_SMT_TAC[tr_matrix_kronecker; RESTRICTION_EXTENSION; IN_CROSS]);;

let ABC_COST_RESTORE_RESULT_ROBUST_CONGR = prove
 (`!(r:A ring) n (bs:B->bool) (vs:V->bool) (hs:H->bool) (ds:D->bool) beta
    dec proj plus P Q P' Q'.
        (!h kk. h IN hs /\ kk IN ds ==> P h kk = P' h kk /\ Q h kk = Q' h kk) /\
        abc_cost_restore_robust r n bs vs hs ds beta dec proj plus P' Q'
        ==> abc_cost_restore_robust r n bs vs hs ds beta dec proj plus P Q`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[abc_cost_restore_robust] THEN
  SUBGOAL_THEN
   `(!(s1:(num->V)->bool) (t1:(num->B)->bool) a.
       tr_matrix_kronecker r s1 t1 hs ds a (P:H->D->A) =
       tr_matrix_kronecker r s1 t1 hs ds a P') /\
    (!(s1:(num->B)->bool) (t1:(num->B)->bool) a.
       tr_matrix_kronecker r s1 t1 hs ds a (Q:H->D->A) =
       tr_matrix_kronecker r s1 t1 hs ds a Q')`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[ABC_COST_RESTORE_RESULT_KRONECKER_CONGR]);;

(* Zero probes on the rows and columns are restored by every decoder.        *)

let ABC_COST_RESTORE_RESULT_ROBUST_ZERO = prove
 (`!(r:A ring) n (bs:B->bool) (vs:V->bool) (hs:H->bool) (ds:D->bool) beta
    dec proj plus P Q.
        dec IN rmatrix r (cartesian_product {j | j < n} (\j. bs) CROSS hs)
                 (cartesian_product {j | j < n} (\j. vs) CROSS hs) /\
        (!h kk. h IN hs /\ kk IN ds ==> P h kk = ring_0 r /\ Q h kk = ring_0 r)
        ==> abc_cost_restore_robust r n bs vs hs ds beta dec proj plus P Q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COST_RESTORE_RESULT_ROBUST_CONGR THEN
  REPEAT(EXISTS_TAC `rmatrix_0 (r:A ring) (hs:H->bool) (ds:D->bool)`) THEN
  ASM_SIMP_TAC[rmatrix_0; RESTRICTION] THEN REWRITE_TAC[GSYM rmatrix_0] THEN
  MATCH_MP_TAC ABC_COST_RESTORE_ROBUST_ZERO THEN ASM_MESON_TAC[RMATRIX_ENTRY]);;

(* A property of all words with letters in s holds on the cartesian power.   *)

let ABC_COST_RESTORE_RESULT_FORALL_CP = prove
 (`!(n:num) (s:B->bool) P.
        (!e. (!j. j < n ==> e j IN s) ==> P e)
        ==> !e. e IN cartesian_product {j | j < n} (\j. s) ==> P e`,
  SIMP_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: the reduced stacks are stacks.                            *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_RESTORE_RESULT_IS_STACK = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) p (res:(A)abc_cost_data_residue) z.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_residue k sc d p res /\
        abc_cost_data_blocks k sc d z
        ==> abc_cost_restore_is_stack (integer_mod_ring p) (abc_scale_n sc)
              (abc_cost_data_minus_set d) (abc_cost_data_d d)
              (abc_cost_data_plus_set d) (ixnums (abc_scale_big_n sc))
              (abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d))
              (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))
              (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d))
              (abc_cost_data_minus d) (abc_cost_data_plus d)
              (\c t. abc_transport_red p
                       (abc_cost_data_r d (abc_cost_data_label c) t))
              (\c j h kk. abc_cost_data_residue_red res
                            (z (abc_cost_data_label c) j h kk))
              (\x. abc_cost_data_residue_red res
                     (abc_cost_data_stack k sc d z x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_restore_is_stack] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `i IN ixnums (abc_scale_big_n sc)` THEN
  REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ABC_COST_DATA_LABEL] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
    (ISPECL [`k:A ring`; `integer_mod_ring p`;
             `abc_cost_data_residue_red (res:(A)abc_cost_data_residue)`]
       ABC_COST_DATA_MAP_STACK_APPLY) (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[abc_cost_data_residue]; ALL_TAC] THEN
    REWRITE_TAC[abc_cost_data_x; abc_cost_data_base; abc_cost_data_m_leg;
                abc_cost_data_minus_n; abc_cost_data_plus_n; abc_cost_data_dn;
                TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_transport_red; INTEGER_MOD_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the tail through three wires and the routing.            *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_RESTORE_RESULT_ROUTE_CHEAP = prove
 (`!(k:A ring) cheap (a:real^2) (l:real^2) (m:real^2) (t:real^2)
    (alpha:idx->bool) (X:idx->bool) (Y:idx->bool) (delta:idx->bool)
    (B:idx->bool) (V:idx->bool) (H:idx->bool) (d:idx->bool)
    (lab:idx->bool) (tag:idx->bool) mx ly U P D b.
        abc_cost_upper_price k cheap /\
        FINITE alpha /\ FINITE X /\ FINITE Y /\ FINITE delta /\
        FINITE B /\ FINITE V /\ FINITE H /\ FINITE d /\
        FINITE lab /\ FINITE tag /\
        (!x. x IN X ==> mx x IN alpha) /\
        (!y. y IN Y ==> ly y IN delta) /\
        (!w. w IN ixprod B (ixprod X (ixprod (ixprod lab Y) V))
             ==> U w IN ring_carrier k) /\
        (!i j h kk. i IN lab /\ j IN tag /\ h IN H /\ kk IN d
                    ==> P i j h kk IN ring_carrier k) /\
        (!e q h v h'. e IN delta /\ q IN B /\ h IN H /\ v IN V /\ h' IN H
                      ==> D e (q,h) (v,h') IN ring_carrier k) /\
        cheap (abc_cost_restore_quad a l m t B X (ixprod lab Y) V) U b
        ==> cheap
              (tr_tensor_layout_prod
                 (tr_tensor_layout_prod
                    (abc_cost_restore_quad a l m t alpha X
                       (ixprod lab (ixprod tag (ixprod Y d))) delta)
                    (tr_tensor_layout_atom t H))
                 (tr_tensor_layout_wire a t B))
              (abc_cost_restore_route k V H mx ly U P D)
              (((b + dist(a,l) * lib_rlog(&(CARD alpha))) +
                dist(m,t) * lib_rlog(&(CARD delta))) +
               dist(m,t) * lib_rlog(&(CARD H)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:real^2`,`:S`] (SPEC_ALL ABC_COST_RESTORE_ROUTE_RES)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
    `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
    ABC_COST_UPPER_PRICE_RES_PRIME)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. w IN tr_tensor_layout_fmt
               (abc_cost_restore_quad (a:real^2) l m t B X (ixprod lab Y) V)
        ==> (U:idx->A) w IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[abc_cost_restore_quad; TR_TENSOR_LAYOUT_REL_PROD;
                 TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC ABC_COST_RESTORE_RESULT_TMUL_CARRIER THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[ABC_COST_RESTORE_RESULT_WIRE_CARRIER];
    REPLICATE_TAC 2
     (MATCH_MP_TAC ABC_COST_UPPER_PRICE_TMUL_PRIME THEN
      ASM_SIMP_TAC[ABC_COST_UPPER_PRICE_WIRE;
                   ABC_COST_RESTORE_RESULT_WIRE_CARRIER] THEN
      CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC ABC_COST_RESTORE_RESULT_TMUL_CARRIER THEN
               CONJ_TAC) THEN
        ASM_REWRITE_TAC[ABC_COST_RESTORE_RESULT_WIRE_CARRIER];
        ALL_TAC]) THEN
    ASM_SMT_TAC[ABC_COST_UPPER_PRICE_TMUL_PRIME; ABC_COST_UPPER_PRICE_WIRE;
      ABC_COST_RESTORE_RESULT_WIRE_CARRIER]]);;

let ABC_COST_RESTORE_RESULT_LABEL_LT = prove
 (`!c N. c IN ixnums N ==> abc_cost_data_label c < N`,
  MATCH_ACCEPT_TAC ABC_COST_STACK_BOUND_INTERFACE_LABEL_LT);;

let ABC_COST_RESTORE_RESULT_WORD_IN = prove
 (`!n X (c:idx).
        c IN ixpow X n
        ==> abc_cost_tail_word n c IN cartesian_product {j | j < n} (\j. X)`,
  SIMP_TAC[ABC_COST_TAIL_WORD]);;

let ABC_COST_RESTORE_RESULT_LAYOUT_FINITE = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> FINITE (abc_cost_data_minus_n sc d) /\
            FINITE (abc_cost_data_dn sc d) /\
            FINITE (abc_cost_data_m_leg sc d) /\
            FINITE (abc_cost_data_plus_n sc d)`,
  MATCH_ACCEPT_TAC ABC_COST_MARKED_RESULT_LAYOUT_FINITE);;

let ABC_COST_RESTORE_RESULT_LAYOUT_FMT = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> tr_tensor_layout_fmt (abc_cost_data_layout sc d) =
            abc_cost_data_x sc d`,
  MESON_TAC[ABC_COST_STACK_BOUND_INTERFACE_LAYOUT_FMT]);;

let ABC_COST_RESTORE_RESULT_AT = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data) (f:idx->B) (g:idx->C).
        abc_cost_data k sc lab d /\
        (!x y. ixfst(ixfst x) = ixfst(ixfst y) ==> f x = f y) /\
        (!x y. ixsnd(ixsnd(ixsnd(ixfst x))) = ixsnd(ixsnd(ixsnd(ixfst y))) /\
               ixsnd x = ixsnd y
               ==> g x = g y)
        ==> tr_tensor_layout_at (abc_cost_data_layout sc d)
              (abc_cost_scene_a (abc_scale_scene sc)) f /\
            tr_tensor_layout_at (abc_cost_data_layout sc d)
              (abc_cost_scene_t (abc_scale_scene sc)) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_RESTORE_RESULT_FINITE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ABC_COST_RESTORE_RESULT_LAYOUT_FINITE) THEN
  REWRITE_TAC[tr_tensor_layout_at; abc_cost_data_layout;
              abc_cost_data_base_layout] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM]);;

(* ------------------------------------------------------------------------- *)
(* Internal lemma: the general error bound.                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_RESTORE_RESULT_CHEAP_ERROR = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) p (res:(A)abc_cost_data_residue)
    (cheap:(real^2)layout->(idx->int)->real->bool) w n
    (P:idx->idx->idx->idx->int) (Q:idx->idx->idx->idx->int)
    (U:idx->int) (U':idx->int)
    (D:(num->idx)->(num->idx)#idx->(num->idx)#idx->int) (E:idx->int).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_residue k sc d p res /\
        abc_cost_upper_price (integer_mod_ring p) cheap /\
        abc_cost_upper_price_has_mid (integer_mod_ring p) cheap w n /\
        &2 <= w /\
        CARD (abc_cost_tail_idx (abc_scale_n sc) (ixnums (abc_scale_big_n sc))
                (abc_cost_data_d d) (abc_cost_data_residue_b res)
                (abc_cost_data_residue_v res)) <= n /\
        (!i j h kk.
           i IN ixnums (abc_scale_big_n sc) /\
           j IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
           h IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
           kk IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
           ==> P i j h kk IN ring_carrier (integer_mod_ring p) /\
               Q i j h kk IN ring_carrier (integer_mod_ring p)) /\
        abc_cost_restore_is_stack (integer_mod_ring p) (abc_scale_n sc)
          (abc_cost_data_minus_set d) (abc_cost_data_d d)
          (abc_cost_data_plus_set d) (ixnums (abc_scale_big_n sc))
          (abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d))
          (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))
          (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d))
          (abc_cost_data_minus d) (abc_cost_data_plus d)
          (\c t. abc_transport_red p
                   (abc_cost_data_r d (abc_cost_data_label c) t)) P U /\
        abc_cost_restore_is_stack (integer_mod_ring p) (abc_scale_n sc)
          (abc_cost_data_minus_set d) (abc_cost_data_d d)
          (abc_cost_data_plus_set d) (ixnums (abc_scale_big_n sc))
          (abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d))
          (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))
          (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d))
          (abc_cost_data_minus d) (abc_cost_data_plus d)
          (\c t. abc_transport_red p
                   (abc_cost_data_r d (abc_cost_data_label c) t)) Q U' /\
        (!e. e IN cartesian_product {t | t < abc_scale_n sc}
                    (\t. abc_cost_data_plus_set d)
             ==> D e IN
                 rmatrix (integer_mod_ring p)
                   (cartesian_product {t | t < abc_scale_n sc}
                      (\t. abc_cost_data_residue_b res) CROSS
                    abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d))
                   (cartesian_product {t | t < abc_scale_n sc}
                      (\t. abc_cost_data_residue_v res) CROSS
                    abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d))) /\
        (!e i j.
           e IN cartesian_product {t | t < abc_scale_n sc}
                  (\t. abc_cost_data_plus_set d) /\
           i IN ixnums (abc_scale_big_n sc) /\
           j IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d)
           ==> abc_cost_restore_robust (integer_mod_ring p) (abc_scale_n sc)
                 (abc_cost_data_residue_b res) (abc_cost_data_residue_v res)
                 (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))
                 (abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d))
                 (abc_scale_beta sc) (D e) (abc_cost_data_residue_pi res)
                 (\t. abc_cost_data_residue_fplus res (abc_cost_data_label i) t
                        (e t))
                 (P i j) (Q i j)) /\
        (!y. y IN tr_tensor_layout_fmt
                    (tr_tensor_layout_prod (abc_cost_data_layout sc d)
                       (tr_tensor_layout_wire
                          (abc_cost_scene_a (abc_scale_scene sc))
                          (abc_cost_scene_t (abc_scale_scene sc))
                          (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc))))
             ==> E y =
                 ring_sub (integer_mod_ring p)
                   (abc_cost_act (integer_mod_ring p)
                      (ixpow (abc_cost_data_residue_v res) (abc_scale_n sc))
                      (abc_loose_probe_data_row
                         (abc_cost_data_to_loose_probe_data d))
                      (abc_cost_restore_feed (integer_mod_ring p) (abc_scale_n sc)
                         (abc_cost_data_residue_v res)
                         (abc_cost_data_residue_b res)
                         (abc_cost_data_residue_fminus res))
                      (abc_cost_restore_read_kernel (abc_scale_n sc) D) U y)
                   (tr_tensor_tmul (integer_mod_ring p) U'
                      (tr_tensor_wire (integer_mod_ring p)) y))
        ==> cheap
              (tr_tensor_layout_prod (abc_cost_data_layout sc d)
                 (tr_tensor_layout_wire (abc_cost_scene_a (abc_scale_scene sc))
                    (abc_cost_scene_t (abc_scale_scene sc))
                    (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc))))
              E
              (abc_cost_data_p sc d +
               dist(abc_cost_scene_a (abc_scale_scene sc),
                    abc_cost_scene_t (abc_scale_scene sc)) *
               log(&(CARD (ixpow (abc_cost_data_residue_b res)
                                 (abc_scale_n sc)))) -
               &(abc_scale_n sc) * abc_scale_s sc pow 180)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_RESTORE_RESULT_FINITE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_cost_data_residue]) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_COST_TAIL_SPEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o INST
   [`integer_mod_ring p`,`k:int ring`;
    `ixpow (abc_cost_data_minus_set (d:(A,num)abc_cost_data)) (abc_scale_n sc)`,
    `alpha:idx->bool`;
    `ixpow (abc_cost_data_plus_set (d:(A,num)abc_cost_data)) (abc_scale_n sc)`,
    `delta:idx->bool`;
    `abc_loose_probe_data_row
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`,
    `H:idx->bool`;
    `abc_loose_probe_data_col
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`,
    `d:idx->bool`;
    `abc_loose_probe_data_alt
       (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`,
    `tag:idx->bool`;
    `\x. ixfun {t | t < abc_scale_n sc}
           (\t. abc_cost_data_minus (d:(A,num)abc_cost_data)
                  (ixapp {t | t < abc_scale_n sc} x t))`,
    `mx:idx->idx`;
    `\y. ixfun {t | t < abc_scale_n sc}
           (\t. abc_cost_data_plus (d:(A,num)abc_cost_data)
                  (ixapp {t | t < abc_scale_n sc} y t))`,
    `ly:idx->idx`;
    `\e qh vh. (D:(num->idx)->(num->idx)#idx->(num->idx)#idx->int)
                 (abc_cost_tail_word (abc_scale_n sc) e)
                 (abc_cost_tail_word (abc_scale_n sc) (FST qh),SND qh)
                 (abc_cost_tail_word (abc_scale_n sc) (FST vh),SND vh)`,
    `D:idx->idx#idx->idx#idx->int`] o
   PART_MATCH (last o conjuncts o lhand)
    (REWRITE_RULE[abc_cost_restore_quad] ABC_COST_RESTORE_RESULT_ROUTE_CHEAP) o
   concl) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXNUMS;
               abc_cost_data_dn; TR_BASIC_IXFUN_IN_IXPOW;
               TR_BASIC_IXAPP_IN_IXPOW; ABC_COST_RESTORE_RESULT_TAIL_CARRIER;
               abc_cost_tail_idx] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RMATRIX_ENTRY; IN_CROSS; ABC_COST_TAIL_WORD]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_COST_RESTORE_RESULT_CHEAP_CONGR) THEN
  REWRITE_TAC[abc_cost_data_layout; abc_cost_data_base_layout;
              abc_cost_data_m_leg; abc_cost_data_minus_n;
              abc_cost_data_plus_n; abc_cost_data_dn] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `integer_mod_ring p` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[abc_cost_restore_route] THEN ASM_SMT_TAC[RING_SUM; RING_0];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:idx` o
      check (free_in `E:idx->int` o concl)) THEN
    ASM_REWRITE_TAC[abc_cost_data_layout; abc_cost_data_base_layout;
                    abc_cost_data_m_leg; abc_cost_data_minus_n;
                    abc_cost_data_plus_n; abc_cost_data_dn] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      ABC_COST_RESTORE_TEST_ERROR) THEN
    MAP_EVERY EXISTS_TAC
     [`abc_cost_data_minus_set (d:(A,num)abc_cost_data)`;
      `abc_cost_data_d (d:(A,num)abc_cost_data)`;
      `abc_cost_data_plus_set (d:(A,num)abc_cost_data)`;
      `abc_loose_probe_data_col
         (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
      `ixnums (abc_scale_big_n sc)`;
      `abc_loose_probe_data_alt
         (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`;
      `Q:idx->idx->idx->idx->int`;
      `abc_cost_data_residue_pi (res:(A)abc_cost_data_residue)`] THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; TR_BASIC_FINITE_IXNUMS;
                 ABC_COST_RESTORE_RESULT_BETA; abc_transport_red;
                 ABC_COST_TAIL_RESULT_RED_CARRIER;
                 ABC_COST_RESTORE_RESULT_LABEL_LT] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
      TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_FINITE_IXPOW; TR_BASIC_FINITE_IXNUMS];
    ASM_SMT_TAC[abc_cost_data_p; abc_cost_data_minus_n; abc_cost_data_plus_n;
      abc_cost_data_dn; ABC_COST_RESTORE_RESULT_RLOG;
      ABC_COST_RESTORE_RESULT_IXPOW]]);;

(* ------------------------------------------------------------------------- *)
(* The test.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_TEST_SPEC = prove
 (`!(k:A ring) (sc:real#num) (d:(A,num)abc_cost_data) (p:num)
     (res:(A)abc_cost_data_residue)
     (cheap:(real^2)layout->(idx->int)->real->bool) (w:real) (n:num).
        field k /\ number_field k /\ abc_scale sc /\
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        abc_cost_data_residue k sc d p res /\
        abc_cost_upper_price (integer_mod_ring p) cheap /\
        abc_cost_upper_price_has_mid (integer_mod_ring p) cheap w n /\
        &2 <= w /\
        CARD (abc_cost_tail_idx (abc_scale_n sc) (ixnums (abc_scale_big_n sc))
                (abc_cost_data_d d) (abc_cost_data_residue_b res)
                (abc_cost_data_residue_v res)) <= n
        ==> !i. i < abc_scale_big_n sc
                ==> abc_cost_has_test (integer_mod_ring p) cheap
                      (abc_cost_scene_a (abc_scale_scene sc))
                      (abc_cost_scene_t (abc_scale_scene sc))
                      (ixpow (abc_cost_data_residue_b res) (abc_scale_n sc))
                      (ixpow (abc_cost_data_residue_v res) (abc_scale_n sc))
                      (abc_loose_probe_data_row
                         (abc_cost_data_to_loose_probe_data d))
                      (abc_cost_data_layout sc d)
                      (\x. abc_cost_data_residue_red res
                             (abc_cost_data_u k sc d i x))
                      (\x. abc_cost_data_residue_red res
                             (abc_cost_data_c k sc d i x))
                      (abc_cost_data_p sc d +
                       dist(abc_cost_scene_a (abc_scale_scene sc),
                            abc_cost_scene_t (abc_scale_scene sc)) *
                       log(&(CARD (ixpow (abc_cost_data_residue_b res)
                                         (abc_scale_n sc)))) -
                       &(abc_scale_n sc) * abc_scale_s sc pow 180)`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN X_GEN_TAC `target:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_COST_RESTORE_RESULT_FINITE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [abc_cost_data_residue]) THEN
  SUBGOAL_THEN
   `abc_cost_data_residue_red (res:(A)abc_cost_data_residue) (ring_0 (k:A ring)) =
    ring_0 (integer_mod_ring p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    ABC_COST_RESTORE_RESULT_PROBE_INTEGRAL)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    RING_HOMOMORPHISM_IN_CARRIER)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `target:num` o
    GENL [`target:num`; `delta:num->idx`] o
    PART_MATCH (last o conjuncts o lhand)
      ABC_COST_RESTORE_RESTORING_DECODER o concl) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; IN_ELIM_THM; RIGHT_IMP_EXISTS_THM;
    SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(num->idx)->(num->idx)#idx->(num->idx)#idx->int`
   (LABEL_TAC "D" o MATCH_MP ABC_COST_RESTORE_RESULT_FORALL_CP)) THEN
  REWRITE_TAC[abc_cost_has_test; abc_cost_data_u; abc_cost_data_c] THEN
  MAP_EVERY EXISTS_TAC
   [`abc_cost_restore_feed (integer_mod_ring p) (abc_scale_n sc)
       (abc_cost_data_residue_v (res:(A)abc_cost_data_residue))
       (abc_cost_data_residue_b res) (abc_cost_data_residue_fminus res)`;
    `abc_cost_restore_read_kernel (abc_scale_n sc)
       (D:(num->idx)->(num->idx)#idx->(num->idx)#idx->int)`] THEN
  GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
   [TR_ASM_MATCH_MP_TAC ABC_COST_RESTORE_RESULT_AT THEN
    ASM_SIMP_TAC[FUN_EQ_THM; abc_cost_restore_feed; abc_cost_restore_read_kernel];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABC_COST_RESTORE_RESULT_LAYOUT_FMT) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[abc_cost_restore_feed] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RMATRIX_ENTRY THEN
    ASM_SMT_TAC[TR_MATRIX_APPROX_PI_KRONECKER_IN_RMATRIX;
      ABC_COST_RESTORE_RESULT_WORD_IN];
    REWRITE_TAC[abc_cost_restore_read_kernel; abc_cost_data_x;
                abc_cost_data_base] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MAP_EVERY ASSUME_TAC o ABC_COST_RESTORE_RESULT_IXPROD_RULE)
      STRIP_ASSUME_TAC) THEN
    ASM_SMT_TAC[RMATRIX_ENTRY; IN_CROSS; ABC_COST_RESTORE_RESULT_WORD_IN;
      abc_cost_data_plus_n];
    MATCH_MP_TAC ABC_COST_RESTORE_RESULT_CHEAP_ERROR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `p:num`; `w:real`; `n:num`;
      `\c j h kk. abc_cost_data_residue_red (res:(A)abc_cost_data_residue)
                    (abc_cost_data_old (k:A ring) (d:(A,num)abc_cost_data) target
                       (abc_cost_data_label c) j h kk)`;
      `\(i:idx) (j:idx) (h:idx) (kk:idx). ring_0 (integer_mod_ring p)`;
      `\x. abc_cost_data_residue_red (res:(A)abc_cost_data_residue)
             (abc_cost_data_stack (k:A ring) sc (d:(A,num)abc_cost_data)
                (abc_cost_data_old k d target) x)`;
      `\z:idx. ring_0 (integer_mod_ring p)`;
      `D:(num->idx)->(num->idx)#idx->(num->idx)#idx->int`] THEN
    ASM_REWRITE_TAC[ABC_COST_RESTORE_IS_STACK_ZERO; RING_0] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `sc:real#num`; `d:(A,num)abc_cost_data`;
                    `target:num`] ABC_COST_RESTORE_RESULT_OLD_BLOCKS) THEN
      ASM_SMT_TAC[abc_cost_data_blocks; ABC_COST_RESTORE_RESULT_LABEL_LT];
      ASM_SIMP_TAC[ABC_COST_RESTORE_RESULT_IS_STACK;
                   ABC_COST_RESTORE_RESULT_OLD_BLOCKS];
      ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXNUMS;
                  ABC_COST_DATA_LABEL] THEN
      X_GEN_TAC `e:num->idx` THEN DISCH_TAC THEN
      X_GEN_TAC `i0:num` THEN DISCH_TAC THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      REMOVE_THEN "D" (MP_TAC o SPEC `e:num->idx`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[abc_cost_data_old] THEN
      ASM_CASES_TAC `(i0:num) < target` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`i0:num`; `j:idx`]) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ]
          ABC_COST_RESTORE_RESULT_ROBUST_CONGR) THEN
        REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[rmatrix_sub; rmatrix_0; RESTRICTION] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
        ASM_SIMP_TAC[RING_OF_INTEGERS];
        ASM_SIMP_TAC[ABC_COST_RESTORE_RESULT_ROBUST_ZERO]];
      ASM_SIMP_TAC[tr_tensor_tmul; RING_MUL_LZERO;
        ABC_COST_RESTORE_RESULT_WIRE_CARRIER; RING_SUB_RZERO; abc_cost_act;
        RING_SUM]];
    MATCH_MP_TAC ABC_COST_RESTORE_RESULT_CHEAP_ERROR THEN
    (let P =
      `\c j h kk. abc_cost_data_residue_red (res:(A)abc_cost_data_residue)
                    (abc_cost_data_spike (k:A ring) (d:(A,num)abc_cost_data)
                       target
                       (abc_loose_probe_data_probe
                          (abc_cost_data_to_loose_probe_data d) target
                          (abc_loose_probe_data_first
                             (abc_cost_data_to_loose_probe_data d)))
                       (abc_cost_data_label c) j h kk)`
     and U =
      `\x. abc_cost_data_residue_red (res:(A)abc_cost_data_residue)
             (abc_cost_data_stack (k:A ring) sc (d:(A,num)abc_cost_data)
                (abc_cost_data_spike k d target
                   (abc_loose_probe_data_probe
                      (abc_cost_data_to_loose_probe_data d) target
                      (abc_loose_probe_data_first
                         (abc_cost_data_to_loose_probe_data d)))) x)` in
     MAP_EVERY EXISTS_TAC
      [`k:A ring`; `p:num`; `w:real`; `n:num`; P; P; U; U;
       `D:(num->idx)->(num->idx)#idx->(num->idx)#idx->int`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `sc:real#num`; `d:(A,num)abc_cost_data`;
                    `target:num`] ABC_COST_RESTORE_RESULT_SPIKE_BLOCKS) THEN
      ASM_SMT_TAC[abc_cost_data_blocks; ABC_COST_RESTORE_RESULT_LABEL_LT];
      ASM_SIMP_TAC[ABC_COST_RESTORE_RESULT_IS_STACK;
                   ABC_COST_RESTORE_RESULT_SPIKE_BLOCKS];
      ASM_SIMP_TAC[ABC_COST_RESTORE_RESULT_IS_STACK;
                   ABC_COST_RESTORE_RESULT_SPIKE_BLOCKS];
      ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXNUMS;
                  ABC_COST_DATA_LABEL] THEN
      X_GEN_TAC `e:num->idx` THEN DISCH_TAC THEN
      X_GEN_TAC `i0:num` THEN DISCH_TAC THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      REMOVE_THEN "D" (MP_TAC o SPEC `e:num->idx`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[abc_cost_data_spike] THEN
      ASM_CASES_TAC
       `(i0:num) = target /\
        (j:idx) = abc_loose_probe_data_first
                    (abc_cost_data_to_loose_probe_data (d:(A,num)abc_cost_data))`
      THEN ASM_SIMP_TAC[ABC_COST_RESTORE_RESULT_ROBUST_ZERO]]]);;

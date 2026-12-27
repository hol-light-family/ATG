(* ========================================================================= *)
(* Stack tensors (sections 11 and 12). The sites from the master scale; the  *)
(* stack index (masks at A, transport column at L, tag (label,               *)
(* alternative), transport row and probe column at M, masks at T, probe      *)
(* row at T); the stack of a family of probe blocks (transport coefficients  *)
(* times the probe entry on matching masks); the stacks U j (differences     *)
(* from the first probe on the first j labels) and C target (the first       *)
(* probe at the target), and the reference price.                            *)
(*                                                                           *)
(*   abc_scale_scene sc                  the scene of the scale sc           *)
(*   abc_cost_data_minus_n sc d, _plus_n sc d, _dn sc d, _m_leg sc d,        *)
(*   _base sc d, _x sc d                 formats (at A, T, L, M; of the base *)
(*                                       index; of the stack index)          *)
(*   abc_cost_data_base_layout sc d, abc_cost_data_layout sc d               *)
(*                                       their layouts on the sites          *)
(*   abc_cost_data_blocks k sc d z       the typing of the probe blocks z    *)
(*   abc_cost_data_label c               the number i of a label code Ixn i  *)
(*   abc_cost_data_stack k sc d z        the stack of z                      *)
(*   abc_cost_data_old k d j, abc_cost_data_spike k d target zm              *)
(*                                       the blocks of U j and of C target   *)
(*   abc_cost_data_u k sc d j, abc_cost_data_c k sc d target                 *)
(*                                       the stacks U j and C target         *)
(*   abc_cost_data_p sc d                the reference price                 *)
(*   ABC_COST_DATA_LAYOUT_SUPP, ABC_COST_DATA_STACK_APPLY,                   *)
(*   ABC_COST_DATA_MAP_STACK_APPLY       the support of the layout, the      *)
(*                                       entries of the stack, and these     *)
(*                                       under a ring homomorphism           *)
(*   ABC_COST_STACK_BOUND_INTERFACE_*    auxiliary lemmas of valid data (at  *)
(*                                       the end of the file)                *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_data.ml, ABC/abc_probes.ml,                        *)
(* ABC/abc_cost_scene.ml).                                                   *)
(* - The data are d:(A,num)abc_cost_data (validity                           *)
(*   abc_cost_data k sc {i | i < abc_scale_big_n sc} d where needed); the    *)
(*   scale is sc:real#num; the components of the probe data are read         *)
(*   through abc_cost_data_to_loose_probe_data.                              *)
(* - Formats: the tuples of length abc_scale_n sc over a format X are        *)
(*   ixpow X (abc_scale_n sc); a label i < abc_scale_big_n sc in the tensor  *)
(*   index is the code Ixn i, format ixnums (abc_scale_big_n sc), read back  *)
(*   by abc_cost_data_label. The stack index ((a, x, (i, l, y, c), b), r)    *)
(*   is ixpair (ixpair a (ixpair x (ixpair (ixpair i (ixpair l (ixpair y     *)
(*   c))) b))) r.                                                            *)
(* - Blocks: a family of probe blocks is z:num->idx->idx->idx->A (label,     *)
(*   alternative, row, column), with the typing predicate                    *)
(*   abc_cost_data_blocks (entries integral on the formats).                 *)
(*   abc_cost_data_old and abc_cost_data_spike are such families (entries    *)
(*   outside the formats are irrelevant).                                    *)
(* - The stack and its relatives are computed over k (the operations of      *)
(*   ring_of_integers k are those of k); the integer transport entries       *)
(*   abc_cost_data_r are cast by ring_of_int k; the conditions on the masks  *)
(*   a, b (the values of abc_cost_data_minus d on x, of abc_cost_data_plus d *)
(*   on y) are equations of codes (ixfun). abc_cost_data_p uses log of the   *)
(*   cardinals of the formats.                                               *)
(* - ABC_COST_DATA_MAP_STACK_APPLY: f is a ring homomorphism from            *)
(*   ring_of_integers k to a ring a'; the entry rule holds on the stack      *)
(*   format abc_cost_data_x sc d for typed blocks.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_data.ml";;
needs "ABC/abc_cost_scene.ml";;
needs "Tensor/tr_tensor_layout_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_scale_scene = new_definition
 `abc_scale_scene (sc:real#num) = abc_cost_scene_of_scale (abc_scale_s sc)`;;

let abc_cost_data_minus_n = new_definition
 `abc_cost_data_minus_n (sc:real#num) (d:(A,L)abc_cost_data) =
    ixpow (abc_cost_data_minus_set d) (abc_scale_n sc)`;;

let abc_cost_data_plus_n = new_definition
 `abc_cost_data_plus_n (sc:real#num) (d:(A,L)abc_cost_data) =
    ixpow (abc_cost_data_plus_set d) (abc_scale_n sc)`;;

let abc_cost_data_dn = new_definition
 `abc_cost_data_dn (sc:real#num) (d:(A,L)abc_cost_data) =
    ixpow (abc_cost_data_d d) (abc_scale_n sc)`;;

let abc_cost_data_m_leg = new_definition
 `abc_cost_data_m_leg (sc:real#num) (d:(A,L)abc_cost_data) =
    ixprod (ixnums (abc_scale_big_n sc))
      (ixprod (abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d))
         (ixprod (abc_cost_data_dn sc d)
            (abc_loose_probe_data_col
               (abc_cost_data_to_loose_probe_data d))))`;;

let abc_cost_data_base = new_definition
 `abc_cost_data_base (sc:real#num) (d:(A,L)abc_cost_data) =
    ixprod (abc_cost_data_minus_n sc d)
      (ixprod (abc_cost_data_dn sc d)
         (ixprod (abc_cost_data_m_leg sc d) (abc_cost_data_plus_n sc d)))`;;

let abc_cost_data_x = new_definition
 `abc_cost_data_x (sc:real#num) (d:(A,L)abc_cost_data) =
    ixprod (abc_cost_data_base sc d)
      (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d))`;;

let abc_cost_data_base_layout = new_definition
 `abc_cost_data_base_layout (sc:real#num) (d:(A,L)abc_cost_data) =
    tr_tensor_layout_prod
      (tr_tensor_layout_atom (abc_cost_scene_a (abc_scale_scene sc))
         (abc_cost_data_minus_n sc d))
      (tr_tensor_layout_prod
         (tr_tensor_layout_atom (abc_cost_scene_l (abc_scale_scene sc))
            (abc_cost_data_dn sc d))
         (tr_tensor_layout_prod
            (tr_tensor_layout_atom (abc_cost_scene_m (abc_scale_scene sc))
               (abc_cost_data_m_leg sc d))
            (tr_tensor_layout_atom (abc_cost_scene_t (abc_scale_scene sc))
               (abc_cost_data_plus_n sc d))))`;;

let abc_cost_data_layout = new_definition
 `abc_cost_data_layout (sc:real#num) (d:(A,L)abc_cost_data) =
    tr_tensor_layout_prod (abc_cost_data_base_layout sc d)
      (tr_tensor_layout_atom (abc_cost_scene_t (abc_scale_scene sc))
         (abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d)))`;;

let abc_cost_data_blocks = new_definition
 `abc_cost_data_blocks (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
                       (z:num->idx->idx->idx->A) <=>
    !i l r c. i < abc_scale_big_n sc /\
              l IN abc_loose_probe_data_alt
                     (abc_cost_data_to_loose_probe_data d) /\
              r IN abc_loose_probe_data_row
                     (abc_cost_data_to_loose_probe_data d) /\
              c IN abc_loose_probe_data_col
                     (abc_cost_data_to_loose_probe_data d)
              ==> z i l r c IN ring_carrier (ring_of_integers k)`;;

let abc_cost_data_label = new_definition
 `abc_cost_data_label (c:idx) = @i:num. c = Ixn i`;;

let ABC_COST_DATA_LABEL = prove
 (`!i. abc_cost_data_label (Ixn i) = i`,
  REWRITE_TAC[abc_cost_data_label; TR_BASIC_IDX_INJ] THEN MESON_TAC[]);;

(* The stack index w: ixfst w is the base index (a, x, tag, b) with         *)
(* tag = (i, l, y, c); ixsnd w is the probe row r.                          *)

let abc_cost_data_stack = new_definition
 `abc_cost_data_stack (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
                      (z:num->idx->idx->idx->A) =
    \w. if ixfst(ixfst w) =
           ixfun {j | j < abc_scale_n sc}
             (\j. abc_cost_data_minus d
                    (ixapp {j | j < abc_scale_n sc}
                       (ixfst(ixsnd(ixfst w))) j)) /\
           ixsnd(ixsnd(ixsnd(ixfst w))) =
           ixfun {j | j < abc_scale_n sc}
             (\j. abc_cost_data_plus d
                    (ixapp {j | j < abc_scale_n sc}
                       (ixfst(ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst w))))))) j))
        then ring_mul k
               (ring_product k {j | j < abc_scale_n sc}
                  (\j. ring_of_int k
                         (abc_cost_data_r d
                            (abc_cost_data_label
                               (ixfst(ixfst(ixsnd(ixsnd(ixfst w)))))) j
                            (ixapp {j | j < abc_scale_n sc}
                               (ixfst(ixsnd(ixsnd(ixfst(ixsnd(ixsnd
                                  (ixfst w))))))) j)
                            (ixapp {j | j < abc_scale_n sc}
                               (ixfst(ixsnd(ixfst w))) j))))
               (z (abc_cost_data_label (ixfst(ixfst(ixsnd(ixsnd(ixfst w))))))
                  (ixfst(ixsnd(ixfst(ixsnd(ixsnd(ixfst w))))))
                  (ixsnd w)
                  (ixsnd(ixsnd(ixsnd(ixfst(ixsnd(ixsnd(ixfst w))))))))
        else ring_0 k`;;

let abc_cost_data_old = new_definition
 `abc_cost_data_old (k:A ring) (d:(A,num)abc_cost_data) (j:num) =
    \i l r c. if i < j
              then ring_sub k
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i
                        (abc_loose_probe_data_first
                           (abc_cost_data_to_loose_probe_data d)) r c)
                     (abc_loose_probe_data_probe
                        (abc_cost_data_to_loose_probe_data d) i l r c)
              else ring_0 k`;;

let abc_cost_data_spike = new_definition
 `abc_cost_data_spike (k:A ring) (d:(A,num)abc_cost_data) (target:num)
                      (zm:idx->idx->A) =
    \i l r c. if i = target /\
                 l = abc_loose_probe_data_first
                       (abc_cost_data_to_loose_probe_data d)
              then zm r c else ring_0 k`;;

let abc_cost_data_u = new_definition
 `abc_cost_data_u (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data) (j:num) =
    abc_cost_data_stack k sc d (abc_cost_data_old k d j)`;;

let abc_cost_data_c = new_definition
 `abc_cost_data_c (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
                  (target:num) =
    abc_cost_data_stack k sc d
      (abc_cost_data_spike k d target
         (abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d)
            target
            (abc_loose_probe_data_first
               (abc_cost_data_to_loose_probe_data d))))`;;

let abc_cost_data_p = new_definition
 `abc_cost_data_p (sc:real#num) (d:(A,L)abc_cost_data) =
    dist(abc_cost_scene_a (abc_scale_scene sc),
         abc_cost_scene_l (abc_scale_scene sc)) *
    log(&(CARD (abc_cost_data_minus_n sc d))) +
    dist(abc_cost_scene_l (abc_scale_scene sc),
         abc_cost_scene_m (abc_scale_scene sc)) *
    log(&(CARD (abc_cost_data_dn sc d))) +
    dist(abc_cost_scene_m (abc_scale_scene sc),
         abc_cost_scene_t (abc_scale_scene sc)) *
    log(&(CARD (abc_cost_data_plus_n sc d))) +
    dist(abc_cost_scene_m (abc_scale_scene sc),
         abc_cost_scene_t (abc_scale_scene sc)) *
    log(&(CARD (abc_loose_probe_data_row
                  (abc_cost_data_to_loose_probe_data d))))`;;

let ABC_COST_STACK_SUPP_PROD_LEMMA = prove
 (`!(L:(S)layout) M u.
        tr_tensor_layout_supp L SUBSET u /\ tr_tensor_layout_supp M SUBSET u
        ==> tr_tensor_layout_supp (tr_tensor_layout_prod L M) SUBSET u`,
  MESON_TAC[TR_TENSOR_LAYOUT_SUPP_PROD; UNION_SUBSET; SUBSET_TRANS]);;

let ABC_COST_STACK_SUPP_ATOM_LEMMA = prove
 (`!(s:S) X u. FINITE X /\ s IN u
               ==> tr_tensor_layout_supp (tr_tensor_layout_atom s X) SUBSET u`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let ABC_COST_DATA_LAYOUT_SUPP = prove
 (`!(k:A ring) sc (lab:L->bool) d.
        abc_cost_data k sc lab d
        ==> tr_tensor_layout_supp (abc_cost_data_layout sc d) SUBSET
            abc_cost_scene_sites (abc_scale_scene sc)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_data; abc_loose_probe_data] THEN
  STRIP_TAC THEN
  REWRITE_TAC[abc_cost_data_layout; abc_cost_data_base_layout] THEN
  REPEAT((MATCH_MP_TAC ABC_COST_STACK_SUPP_PROD_LEMMA THEN CONJ_TAC) ORELSE
         (MATCH_MP_TAC ABC_COST_STACK_SUPP_ATOM_LEMMA THEN CONJ_TAC)) THEN
  REWRITE_TAC[abc_cost_data_minus_n; abc_cost_data_plus_n; abc_cost_data_dn;
              abc_cost_data_m_leg] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPOW;
    ABC_COST_SCENE_A_MEM; ABC_COST_SCENE_L_MEM; ABC_COST_SCENE_M_MEM;
    ABC_COST_SCENE_T_MEM; TR_BASIC_FINITE_IXNUMS]);;

let ABC_COST_DATA_STACK_APPLY = prove
 (`!(k:A ring) sc d z a x i l y c b r.
        abc_cost_data_stack k sc d z
          (ixpair (ixpair a (ixpair x
             (ixpair (ixpair (Ixn i) (ixpair l (ixpair y c))) b))) r) =
        if a = ixfun {j | j < abc_scale_n sc}
                 (\j. abc_cost_data_minus d
                        (ixapp {j | j < abc_scale_n sc} x j)) /\
           b = ixfun {j | j < abc_scale_n sc}
                 (\j. abc_cost_data_plus d
                        (ixapp {j | j < abc_scale_n sc} y j))
        then ring_mul k
               (ring_product k {j | j < abc_scale_n sc}
                  (\j. ring_of_int k
                         (abc_cost_data_r d i j
                            (ixapp {j | j < abc_scale_n sc} y j)
                            (ixapp {j | j < abc_scale_n sc} x j))))
               (z i l r c)
        else ring_0 k`,
  REWRITE_TAC[abc_cost_data_stack; TR_BASIC_IXPAIR; ABC_COST_DATA_LABEL]);;

(* A homomorphism out of the ring of integers of k, read on the operations   *)
(* of k.                                                                     *)

let ABC_COST_STACK_HOM_INTEGERS_LEMMA = prove
 (`!(k:A ring) (a':B ring) (f:A->B).
        ring_homomorphism (ring_of_integers k,a') f
        ==> (!x y. x IN ring_carrier (ring_of_integers k) /\
                   y IN ring_carrier (ring_of_integers k)
                   ==> f (ring_mul k x y) = ring_mul a' (f x) (f y)) /\
            (!(s:C->bool) (g:C->A).
                   (!i. i IN s ==> g i IN ring_carrier (ring_of_integers k))
                   ==> ring_product k s g IN
                       ring_carrier (ring_of_integers k)) /\
            (!(s:C->bool) (g:C->A).
                   FINITE s /\
                   (!i. i IN s ==> g i IN ring_carrier (ring_of_integers k))
                   ==> f (ring_product k s g) =
                       ring_product a' s (\i. f (g i))) /\
            (!n. f (ring_of_int k n) = ring_of_int a' n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SMT_TAC[RING_PRODUCT_RING_OF_INTEGERS; RING_PRODUCT];
    ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT; RING_PRODUCT_RING_OF_INTEGERS;
      o_DEF];
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_OF_INTEGERS]]);;

let ABC_COST_DATA_MAP_STACK_APPLY = prove
 (`!(k:A ring) (a':B ring) (f:A->B) sc d z a x i l y c b r.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        ring_homomorphism (ring_of_integers k,a') f /\
        abc_cost_data_blocks k sc d z /\
        ixpair (ixpair a (ixpair x
          (ixpair (ixpair (Ixn i) (ixpair l (ixpair y c))) b))) r IN
        abc_cost_data_x sc d
        ==> f (abc_cost_data_stack k sc d z
                 (ixpair (ixpair a (ixpair x
                    (ixpair (ixpair (Ixn i) (ixpair l (ixpair y c))) b))) r)) =
            if a = ixfun {j | j < abc_scale_n sc}
                     (\j. abc_cost_data_minus d
                            (ixapp {j | j < abc_scale_n sc} x j)) /\
               b = ixfun {j | j < abc_scale_n sc}
                     (\j. abc_cost_data_plus d
                            (ixapp {j | j < abc_scale_n sc} y j))
            then ring_mul a'
                   (ring_product a' {j | j < abc_scale_n sc}
                      (\j. ring_of_int a'
                             (abc_cost_data_r d i j
                                (ixapp {j | j < abc_scale_n sc} y j)
                                (ixapp {j | j < abc_scale_n sc} x j))))
                   (f (z i l r c))
            else ring_0 a'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_cost_data_x; abc_cost_data_base; abc_cost_data_m_leg;
              TR_BASIC_IXPAIR_IN_IXPROD; abc_cost_data_blocks] THEN
  STRIP_TAC THEN REWRITE_TAC[ABC_COST_DATA_STACK_APPLY] THEN
  SUBGOAL_THEN `i < abc_scale_big_n sc` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IN_IXNUMS]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_OF_INTEGERS]] THEN
  ASM_SIMP_TAC[ABC_COST_STACK_HOM_INTEGERS_LEMMA; FINITE_NUMSEG_LT;
               RING_OF_INT_IN_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas of valid data, used by the files that use the stacks:    *)
(* the finiteness facts (ABC_COST_STACK_BOUND_INTERFACE_FINITE), the format  *)
(* of the stack layout (_LAYOUT_FMT), the integrality of stacks, of the      *)
(* blocks abc_cost_data_old and abc_cost_data_spike and of the tensors U j   *)
(* and C t (_STACK_INTEGRAL, _OLD_BLOCKS, _SPIKE_BLOCKS, _U_INTEGRAL,        *)
(* _C_INTEGRAL, _PROBE_INTEGRAL), closure of the integers under the ring     *)
(* operations (_OI), and the tactic                                          *)
(* ABC_COST_STACK_BOUND_INTERFACE_FINITE_TAC (finiteness of nested ixprod    *)
(* and ixpow formats).                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_STACK_BOUND_INTERFACE_FINITE = prove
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
                      (abc_cost_data_to_loose_probe_data d))`,
  ASM_SMT_TAC[abc_cost_data; abc_loose_probe_data]);;

let ABC_COST_STACK_BOUND_INTERFACE_FINITE_TAC =
  REPEAT((MATCH_MP_TAC TR_BASIC_FINITE_IXPROD THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC TR_BASIC_FINITE_IXPOW) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS];;

let ABC_COST_STACK_BOUND_INTERFACE_LAYOUT_FMT = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> tr_tensor_layout_fmt (abc_cost_data_layout sc d) =
            abc_cost_data_x sc d /\
            FINITE (abc_cost_data_x sc d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_FINITE) THEN
  REWRITE_TAC[abc_cost_data_layout; abc_cost_data_base_layout; abc_cost_data_x;
              abc_cost_data_base; abc_cost_data_m_leg; abc_cost_data_minus_n;
              abc_cost_data_plus_n; abc_cost_data_dn] THEN
  CONJ_TAC THENL [ALL_TAC; ABC_COST_STACK_BOUND_INTERFACE_FINITE_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ixprod (ixnums (abc_scale_big_n sc))
              (ixprod (abc_loose_probe_data_alt
                         (abc_cost_data_to_loose_probe_data
                            (d:(A,L)abc_cost_data)))
                 (ixprod (ixpow (abc_cost_data_d d) (abc_scale_n sc))
                    (abc_loose_probe_data_col
                       (abc_cost_data_to_loose_probe_data d)))))`
  ASSUME_TAC THENL [ABC_COST_STACK_BOUND_INTERFACE_FINITE_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
               TR_BASIC_FINITE_IXPOW]);;

let ABC_COST_STACK_BOUND_INTERFACE_IXPROD_RULE =
  let rec rule th =
    try let th1 = MATCH_MP TR_BASIC_IXPROD_FST_SND th in
        let ths = CONJUNCTS th1 in
        th :: (rule (el 0 ths) @ rule (el 1 ths))
    with Failure _ -> [th] in
  rule;;

let ABC_COST_STACK_BOUND_INTERFACE_LABEL_LT = prove
 (`!c N. c IN ixnums N ==> abc_cost_data_label c < N`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; ABC_COST_DATA_LABEL]);;

let ABC_COST_STACK_BOUND_INTERFACE_OI = prove
 (`!(k:A ring).
        ring_0 k IN ring_carrier (ring_of_integers k) /\
        (!x y. x IN ring_carrier (ring_of_integers k) /\
               y IN ring_carrier (ring_of_integers k)
               ==> ring_mul k x y IN ring_carrier (ring_of_integers k)) /\
        (!x y. x IN ring_carrier (ring_of_integers k) /\
               y IN ring_carrier (ring_of_integers k)
               ==> ring_sub k x y IN ring_carrier (ring_of_integers k)) /\
        (!x y. x IN ring_carrier (ring_of_integers k) /\
               y IN ring_carrier (ring_of_integers k)
               ==> ring_add k x y IN ring_carrier (ring_of_integers k)) /\
        (!(s:B->bool) (f:B->A).
               (!i. i IN s ==> f i IN ring_carrier (ring_of_integers k))
               ==> ring_product k s f IN ring_carrier (ring_of_integers k)) /\
        (!(s:B->bool) (f:B->A).
               (!i. i IN s ==> f i IN ring_carrier (ring_of_integers k))
               ==> ring_sum k s f IN ring_carrier (ring_of_integers k)) /\
        (!n. ring_of_int k n IN ring_carrier (ring_of_integers k))`,
  ASM_SMT_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; RING_0; RING_OF_INTEGERS;
    RING_MUL; RING_SUB; RING_ADD; RING_PRODUCT_RING_OF_INTEGERS; RING_PRODUCT;
    RING_SUM_RING_OF_INTEGERS; RING_SUM]);;

let ABC_COST_STACK_BOUND_INTERFACE_STACK_INTEGRAL = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) z w.
        abc_cost_data_blocks k sc d z /\ w IN abc_cost_data_x sc d
        ==> abc_cost_data_stack k sc d z w IN
            ring_carrier (ring_of_integers k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_cost_data_x; abc_cost_data_base; abc_cost_data_m_leg] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MAP_EVERY ASSUME_TAC o ABC_COST_STACK_BOUND_INTERFACE_IXPROD_RULE)) THEN
  REWRITE_TAC[abc_cost_data_stack] THEN
  ASM_SMT_TAC[ABC_COST_STACK_BOUND_INTERFACE_OI; abc_cost_data_blocks;
    ABC_COST_STACK_BOUND_INTERFACE_LABEL_LT]);;

let ABC_COST_STACK_BOUND_INTERFACE_PROBE_INTEGRAL = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) i l r c.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        i < abc_scale_big_n sc /\
        l IN abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d) /\
        r IN abc_loose_probe_data_row (abc_cost_data_to_loose_probe_data d) /\
        c IN abc_loose_probe_data_col (abc_cost_data_to_loose_probe_data d)
        ==> abc_loose_probe_data_probe (abc_cost_data_to_loose_probe_data d)
              i l r c IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[abc_cost_data; abc_loose_probe_data] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN NO_TAC) ORELSE
  ASM_MESON_TAC[IN_ELIM_THM]);;

let ABC_COST_STACK_BOUND_INTERFACE_FIRST_IN_ALT = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> abc_loose_probe_data_first (abc_cost_data_to_loose_probe_data d) IN
            abc_loose_probe_data_alt (abc_cost_data_to_loose_probe_data d)`,
  REWRITE_TAC[abc_cost_data; abc_loose_probe_data] THEN MESON_TAC[]);;

let ABC_COST_STACK_BOUND_INTERFACE_OLD_BLOCKS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) j.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d
        ==> abc_cost_data_blocks k sc d (abc_cost_data_old k d j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_cost_data_blocks; abc_cost_data_old] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[ABC_COST_STACK_BOUND_INTERFACE_OI;
    ABC_COST_STACK_BOUND_INTERFACE_PROBE_INTEGRAL;
    ABC_COST_STACK_BOUND_INTERFACE_FIRST_IN_ALT]);;

let ABC_COST_STACK_BOUND_INTERFACE_SPIKE_BLOCKS = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) t (zm:idx->idx->A).
        (!r c. r IN abc_loose_probe_data_row
                      (abc_cost_data_to_loose_probe_data d) /\
               c IN abc_loose_probe_data_col
                      (abc_cost_data_to_loose_probe_data d)
               ==> zm r c IN ring_carrier (ring_of_integers k))
        ==> abc_cost_data_blocks k sc d (abc_cost_data_spike k d t zm)`,
  REWRITE_TAC[abc_cost_data_blocks; abc_cost_data_spike] THEN
  ASM_SMT_TAC[ABC_COST_STACK_BOUND_INTERFACE_OI]);;

let ABC_COST_STACK_BOUND_INTERFACE_U_INTEGRAL = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) j x.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        x IN tr_tensor_layout_fmt (abc_cost_data_layout sc d)
        ==> abc_cost_data_u k sc d j x IN ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[abc_cost_data_u; ABC_COST_STACK_BOUND_INTERFACE_STACK_INTEGRAL;
    ABC_COST_STACK_BOUND_INTERFACE_OLD_BLOCKS;
    ABC_COST_STACK_BOUND_INTERFACE_LAYOUT_FMT]);;

let ABC_COST_STACK_BOUND_INTERFACE_C_INTEGRAL = prove
 (`!(k:A ring) sc (d:(A,num)abc_cost_data) t x.
        abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
        t < abc_scale_big_n sc /\
        x IN tr_tensor_layout_fmt (abc_cost_data_layout sc d)
        ==> abc_cost_data_c k sc d t x IN ring_carrier (ring_of_integers k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_cost_data_c] THEN
  MATCH_MP_TAC ABC_COST_STACK_BOUND_INTERFACE_STACK_INTEGRAL THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_STACK_BOUND_INTERFACE_SPIKE_BLOCKS;
      ABC_COST_STACK_BOUND_INTERFACE_PROBE_INTEGRAL;
      ABC_COST_STACK_BOUND_INTERFACE_FIRST_IN_ALT];
    ASM_MESON_TAC[ABC_COST_STACK_BOUND_INTERFACE_LAYOUT_FMT]]);;

(* The four formats of the layout are finite.                                *)

let ABC_COST_MARKED_RESULT_LAYOUT_FINITE = prove
 (`!(k:A ring) sc lab (d:(A,L)abc_cost_data).
        abc_cost_data k sc lab d
        ==> FINITE (abc_cost_data_minus_n sc d) /\
            FINITE (abc_cost_data_dn sc d) /\
            FINITE (abc_cost_data_m_leg sc d) /\
            FINITE (abc_cost_data_plus_n sc d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP ABC_COST_STACK_BOUND_INTERFACE_FINITE) THEN
  REWRITE_TAC[abc_cost_data_minus_n; abc_cost_data_dn; abc_cost_data_m_leg;
              abc_cost_data_plus_n] THEN
  REPEAT CONJ_TAC THEN ABC_COST_STACK_BOUND_INTERFACE_FINITE_TAC);;

(* ========================================================================= *)
(* Local transformations between graded arrays (a coefficient kernel with    *)
(* finite contributing support, a change of labels and a fresh copy leg),    *)
(* the expanded output of a target sector power, its decomposition by        *)
(* source total degrees (RH_GRADED_TRANSFORM_OUTPUT_EQ_SUM), and the         *)
(* comparison of the target power with the expanded output                   *)
(* (rh_graded_transform_attach: RH_GRADED_TRANSFORM_OUTPUT_ATTACH,           *)
(* _MEM_RANGE_ATTACH, _SECTOR_VIEW_LE).                                      *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_axes.ml).                                 *)
(*  - A transform is a value TR of the record type (A)rh_graded_transform    *)
(*    with constructor RhGradedTransform Rs f B s Qs g U (accessors          *)
(*    rh_graded_transform_rs, _f, _b, _s, _q, _g, _u) that satisfies the     *)
(*    predicate rh_graded_transform k v a b eta_r TR (the conditions on the  *)
(*    data). As in the kernel laws (RH/rh_pressure_sector_law.ml) Rs is a    *)
(*    set of elements of k of absolute value at most 1, U takes values in k  *)
(*    and is pure over subring_generated k Rs; Qs is a set of idx.           *)
(*  - Index formats (codes): the sector indices are rh_graded_indices        *)
(*    (RH/rh_pressure_sector_defs.ml); rh_graded_transform_extra b TR m n e  *)
(*    is the format of m words of length n and total degree e with m * n     *)
(*    values of g; rh_graded_transform_dst b TR m n e is the format of m * n *)
(*    labels of b with such an element. An index i < m * n stands for the    *)
(*    pair (i DIV n, i MOD n): rh_graded_transform_deg b m n z i is the      *)
(*    degree of the letter i MOD n of the word i DIV n.                      *)
(*  - The expanded output is rh_graded_transform_output k b TR m n e; with   *)
(*    it rh_graded_transform_term k a b TR m n z i l d,                      *)
(*    _piece k a b TR m n e d, _live k a b TR m n e d, _attach TR m n x,     *)
(*    _extra_layout b TR m n e, _dst_view b TR m n e. The tensor power is    *)
(*    tr_tensor_tpow k; the sums are ring_sum over the formats; in           *)
(*    rh_graded_transform_piece the condition that f carries the labels of   *)
(*    x to those of y is a pointwise equation on i < m * n; m times e is     *)
(*    written out as ((\x. m * FST e x),(\i. m * SND e i)). The definitions  *)
(*    of rh_graded_transform_output and rh_graded_transform_piece keep the   *)
(*    argument e, which the defining terms do not use.                       *)
(*  - On the live degrees d of a: RH_GRADED_TRANSFORM_LIVE (a d whose piece  *)
(*    is not zero is live), _SCORE (for a live d, m times the score of e is  *)
(*    at most the score of d plus m * n * eta_r), _BOUND (one degree D of a  *)
(*    bounds the live d by m * n times D, for all m and n).                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_axes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Transforms.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_graded_transform_INDUCT,rh_graded_transform_RECURSION = define_type
 "rh_graded_transform =
    RhGradedTransform (A->bool) (idx->idx) ((real^2)view) (real^2)
                      (idx->bool) (idx->idx)
                      (idx->(idx->num)#(idx->num)->(idx->num)#(idx->num)
                          ->idx->A)";;

let rh_graded_transform_rs = define
 `rh_graded_transform_rs
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = rs`;;

let rh_graded_transform_f = define
 `rh_graded_transform_f
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = ff`;;

let rh_graded_transform_b = define
 `rh_graded_transform_b
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = bb`;;

let rh_graded_transform_s = define
 `rh_graded_transform_s
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = ss`;;

let rh_graded_transform_q = define
 `rh_graded_transform_q
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = qs`;;

let rh_graded_transform_g = define
 `rh_graded_transform_g
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = gg`;;

let rh_graded_transform_u = define
 `rh_graded_transform_u
    (RhGradedTransform rs ff bb ss qs gg uu:(A)rh_graded_transform) = uu`;;

let rh_graded_transform = new_definition
 `rh_graded_transform (k:A ring) (v:A->real) (a:(A)rh_graded)
                      (b:(A)rh_graded) (eta_r:real)
                      (TR:(A)rh_graded_transform) <=>
    (!x. x IN rh_graded_transform_rs TR ==> x IN ring_carrier k /\ v x <= &1) /\
    (!l. l IN rh_graded_l a ==> rh_graded_transform_f TR l IN rh_graded_l b) /\
    rh_view_carrier (rh_graded_transform_b TR) = rh_graded_l b /\
    rh_view_le (rh_view_comap (rh_graded_l a) (rh_graded_transform_b TR)
                  (rh_graded_transform_f TR))
               (rh_view_center (rh_graded_label a)) /\
    (!l. l IN rh_graded_l b
         ==> rh_graded_transform_g TR l IN rh_graded_transform_q TR) /\
    rh_view_le (rh_view_center (rh_graded_label b))
               (rh_view_sup (rh_graded_transform_b TR)
                  (rh_view_copy (rh_graded_l b) (rh_graded_transform_s TR)
                     (rh_graded_transform_g TR))) /\
    rh_view_pure (subring_generated k (rh_graded_transform_rs TR))
      (rh_view_prod (rh_view_center (rh_graded_label a))
         (rh_view_prod (rh_graded_degree_view a)
            (rh_view_prod (rh_graded_degree_view b)
               (rh_view_atom (rh_graded_transform_s TR)
                             (rh_graded_transform_q TR)))))
      (\z. rh_graded_transform_u TR (ixfst z)
             (rh_graded_decode a (ixfst (ixsnd z)))
             (rh_graded_decode b (ixfst (ixsnd (ixsnd z))))
             (ixsnd (ixsnd (ixsnd z)))) /\
    (!l e j. l IN rh_graded_l a /\ e IN rh_graded_degrees b /\
             j IN rh_graded_transform_q TR
             ==> FINITE {d | d IN rh_graded_degrees a /\
                             ~(ring_mul k (rh_graded_coeff a l d)
                                 (rh_graded_transform_u TR l d e j) =
                               ring_0 k)}) /\
    (!l' e j. l' IN rh_graded_l b /\ e IN rh_graded_degrees b /\
              j IN rh_graded_transform_q TR
              ==> (if rh_graded_transform_g TR l' = j
                   then rh_graded_coeff b l' e else ring_0 k) =
                  ring_sum k {l | l IN rh_graded_l a /\
                                  rh_graded_transform_f TR l = l'}
                    (\l. ring_sum k (rh_graded_degrees a)
                           (\d. ring_mul k (rh_graded_coeff a l d)
                                  (rh_graded_transform_u TR l d e j)))) /\
    (!l d e j. l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
               e IN rh_graded_degrees b /\ j IN rh_graded_transform_q TR /\
               ~(ring_mul k (rh_graded_coeff a l d)
                   (rh_graded_transform_u TR l d e j) = ring_0 k)
               ==> rh_graded_score b e <= rh_graded_score a d + eta_r)`;;

(* ------------------------------------------------------------------------- *)
(* Index formats, degrees of letters, the expanded output and its pieces.    *)
(* ------------------------------------------------------------------------- *)

let rh_graded_transform_extra = new_definition
 `rh_graded_transform_extra (b:(A)rh_graded) (TR:(A)rh_graded_transform)
                            (m:num) (n:num) (e:(idx->num)#(idx->num)) =
    ixprod (ixpow (rh_graded_word_codes (rh_graded_x b) (rh_graded_i b) n e) m)
           (ixpow (IMAGE (rh_graded_transform_g TR) (rh_graded_l b)) (m * n))`;;

let rh_graded_transform_dst = new_definition
 `rh_graded_transform_dst (b:(A)rh_graded) (TR:(A)rh_graded_transform)
                          (m:num) (n:num) (e:(idx->num)#(idx->num)) =
    ixprod (ixpow (rh_graded_l b) (m * n))
           (rh_graded_transform_extra b TR m n e)`;;

let rh_graded_transform_deg = new_definition
 `rh_graded_transform_deg (b:(A)rh_graded) (m:num) (n:num) (z:idx) (i:num) =
    rh_graded_decode b
      (ixapp {k | k < n} (ixapp {j | j < m} (ixfst z) (i DIV n)) (i MOD n))`;;

let RH_GRADED_TRANSFORM_BLOCK_LT = prove
 (`!m n j i:num. j < m /\ i < n ==> n * j + i < m * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n * (j + 1) <= n * m:num` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[]]);;

let RH_GRADED_TRANSFORM_BLOCK_DIVMOD = prove
 (`!m n k:num. k < m * n
           ==> k DIV n < m /\ k MOD n < n /\ n * (k DIV n) + k MOD n = k`,
  ASM_SMT_TAC[RDIV_LT_EQ]);;

let RH_GRADED_TRANSFORM_BLOCK_SPLIT = prove
 (`!n i j:num. i < n ==> (n * j + i) DIV n = j /\ (n * j + i) MOD n = i`,
  ASM_SMT_TAC[DIV_MULT_ADD; DIV_LT]);;

let RH_GRADED_TRANSFORM_NUMSEG_LT_SUC = prove
 (`!n. {j | j < SUC n} = n INSERT {j | j < n}`,
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC);;

let RH_GRADED_TRANSFORM_ITERATE_NUMSEG_ADD = prove
 (`!op. monoidal op
        ==> !(f:num->D) a b.
              iterate op {k | k < a + b} f =
              op (iterate op {k | k < a} f)
                 (iterate op {i | i < b} (\i. f (a + i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{k | k < a + b} = {k | k < a} UNION IMAGE (\i:num. a + i) {i | i < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k:num < a` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_ARITH_TAC;
      EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC `k - a:num`; STRIP_TAC] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP ITERATE_UNION th) o
      lhand o snd)) THEN
  SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[ITERATE_IMAGE; o_DEF]);;

let RH_GRADED_TRANSFORM_ITERATE_BLOCKS = prove
 (`!op. monoidal op
        ==> !(f:num->D) m n.
              iterate op {k | k < m * n} f =
              iterate op {j | j < m}
                (\j. iterate op {i | i < n} (\i. f (n * j + i)))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [FIRST_ASSUM(fun th -> SIMP_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC;
                                   MATCH_MP ITERATE_CLAUSES th]);
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
    [MATCH_MP RH_GRADED_TRANSFORM_ITERATE_NUMSEG_ADD th]) THEN
  REWRITE_TAC[RH_GRADED_TRANSFORM_NUMSEG_LT_SUC] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP ITERATE_CLAUSES th;
    FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. m * n + i = n * m + i:num` (fun th -> REWRITE_TAC[th]) THENL
   [ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MATCH_ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[monoidal] th))));;

let RH_GRADED_TRANSFORM_RING_PRODUCT_BLOCKS = prove
 (`!(k:A ring) (f:num->A) m n.
        ring_product k {i | i < m * n} f =
        ring_product k {j | j < m}
          (\j. ring_product k {i | i < n} (\i. f (n * j + i)))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC; RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{i | i < SUC m * n} = {i | i < m * n} UNION IMAGE (\i. n * m + i) {i | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; MULT_CLAUSES] THEN
    X_GEN_TAC `p:num` THEN
    SUBGOAL_THEN `n * m = m * n:num` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `p < m * n:num` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `p - m * n:num` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd) THEN
  SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[DISJOINT; IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_GRADED_TRANSFORM_NUMSEG_LT_SUC; RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT;
    IN_ELIM_THM; LT_REFL; RING_PRODUCT] THEN
  ASM_SMT_TAC[o_DEF; RING_MUL_SYM; RING_PRODUCT]);;

let RH_GRADED_TRANSFORM_ITERATE_IN = prove
 (`!(Xs:X->bool) (Is:I->bool) (s:K->bool) f.
        FINITE s /\ (!i. i IN s ==> f i IN rh_graded_degs Xs Is)
        ==> iterate rh_graded_deg_add s f IN rh_graded_degs Xs Is`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_GRADED_TRANSFORM_ITERATE_COMPONENTS] THEN
  UNDISCH_TAC `!i:K. i IN s ==> f i IN rh_graded_degs (Xs:X->bool) (Is:I->bool)` THEN
  REWRITE_TAC[rh_graded_degs; IN_ELIM_THM] THEN ASM_SMT_TAC[NSUM_EQ_0]);;

let RH_GRADED_TRANSFORM_ITERATE_CONST = prove
 (`!(e:(X->num)#(I->num)) m.
        iterate rh_graded_deg_add {j | j < m} (\j. e) =
        ((\x. m * FST e x),(\i. m * SND e i))`,
  SIMP_TAC[RH_GRADED_TRANSFORM_ITERATE_COMPONENTS; FINITE_NUMSEG_LT; NSUM_CONST;
           CARD_NUMSEG_LT]);;

let RH_GRADED_TRANSFORM_EXTRA_WORD = prove
 (`!(b:(A)rh_graded) TR m n e z j.
        z IN rh_graded_transform_extra b TR m n e /\ j < m
        ==> ?w. w IN rh_graded_word rh_graded_deg_add n e /\
                ixapp {j | j < m} (ixfst z) j =
                rh_graded_word_code (rh_graded_x b) (rh_graded_i b) n w`,
  REWRITE_TAC[rh_graded_transform_extra] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[ixpow] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < m}`;
                 `\j:num. rh_graded_word_codes (rh_graded_x (b:(A)rh_graded))
                            (rh_graded_i b) n e`;
                 `ixfst z`; `j:num`] TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; rh_graded_word_codes;
                  IN_IMAGE] THEN
  MESON_TAC[]);;

let RH_GRADED_TRANSFORM_EXTRA_COPY = prove
 (`!(b:(A)rh_graded) TR m n e z i.
        z IN rh_graded_transform_extra b TR m n e /\ i < m * n
        ==> ixapp {j | j < m * n} (ixsnd z) i IN
            IMAGE (rh_graded_transform_g TR) (rh_graded_l b)`,
  REWRITE_TAC[rh_graded_transform_extra] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[ixpow] THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]);;

let RH_GRADED_TRANSFORM_DEG_LETTER = prove
 (`!(b:(A)rh_graded) m n e z j i w.
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        e IN rh_graded_degrees b /\
        w IN rh_graded_word rh_graded_deg_add n e /\
        ixapp {j | j < m} (ixfst z) j =
        rh_graded_word_code (rh_graded_x b) (rh_graded_i b) n w /\
        i < n
        ==> rh_graded_transform_deg b m n z (n * j + i) = w i /\
            w i IN rh_graded_degrees b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_graded_degrees]) THEN
  ASM_SIMP_TAC[rh_graded_transform_deg; RH_GRADED_TRANSFORM_BLOCK_SPLIT;
               rh_graded_degrees; RH_GRADED_WORD_LETTER_LEMMA] THEN
  ASM_SMT_TAC[rh_graded_word_code; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; rh_graded_decode;
    RH_GRADED_DEG_CODE; RH_GRADED_WORD_LETTER_LEMMA]);;

let RH_GRADED_TRANSFORM_DEG_IN = prove
 (`!(b:(A)rh_graded) TR m n e z i.
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        e IN rh_graded_degrees b /\
        z IN rh_graded_transform_extra b TR m n e /\ i < m * n
        ==> rh_graded_transform_deg b m n z i IN rh_graded_degrees b /\
            (!x. FST (rh_graded_transform_deg b m n z i) x <= FST e x) /\
            (!j. SND (rh_graded_transform_deg b m n z i) j <= SND e j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_GRADED_TRANSFORM_BLOCK_DIVMOD) THEN
  MP_TAC(SPECL [`b:(A)rh_graded`; `TR:(A)rh_graded_transform`; `m:num`; `n:num`;
                `e:(idx->num)#(idx->num)`; `z:idx`; `i DIV n`]
         RH_GRADED_TRANSFORM_EXTRA_WORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b:(A)rh_graded`; `m:num`; `n:num`; `e:(idx->num)#(idx->num)`;
                `z:idx`; `i DIV n`; `i MOD n`; `w:num->(idx->num)#(idx->num)`]
         RH_GRADED_TRANSFORM_DEG_LETTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rh_graded_deg_add:(idx->num)#(idx->num)->(idx->num)#(idx->num)->(idx->num)#(idx->num)`;
                 `n:num`; `e:(idx->num)#(idx->num)`;
                 `w:num->(idx->num)#(idx->num)`; `i MOD n`] RH_GRADED_WORD_LE) THEN
  ASM_REWRITE_TAC[RH_GRADED_DEG_ADD_MONOIDAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(idx->num)#(idx->num)` (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[rh_graded_prod_op; rh_graded_fun_op] THEN
  ARITH_TAC);;

let RH_GRADED_TRANSFORM_FINITE_INDICES = prove
 (`!(a:(A)rh_graded) N d.
        FINITE (rh_graded_l a) /\ FINITE (rh_graded_x a) /\
        FINITE (rh_graded_i a) /\ d IN rh_graded_degrees a
        ==> FINITE (rh_graded_indices (rh_graded_l a) (rh_graded_x a)
                                      (rh_graded_i a) N d)`,
  ASM_SMT_TAC[rh_graded_indices; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXPOW;
    RH_GRADED_WORD_LAYOUT_FMT; TR_TENSOR_LAYOUT_FINITE]);;

let RH_GRADED_TRANSFORM_U_IN = prove
 (`!(k:A ring) v a b eta_r TR l d e j.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
        e IN rh_graded_degrees b /\ j IN rh_graded_transform_q TR
        ==> rh_graded_transform_u TR l d e j IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 6 o CONJUNCTS o REWRITE_RULE[rh_graded_transform]) THEN
  REWRITE_TAC[rh_view_pure] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real^2->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `g:real^2->idx->A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ixpair l (ixpair (rh_graded_code (a:(A)rh_graded) d)
                     (ixpair (rh_graded_code (b:(A)rh_graded) e) j))`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_graded]) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; RH_VIEW_REL_CENTER;
               RH_GRADED_DEGREE_VIEW_REL; RH_VIEW_REL_ATOM; FUN_IN_IMAGE;
               TR_BASIC_IXPAIR; GSYM rh_graded_l] THEN
  ASM_SMT_TAC[rh_graded_decode; rh_graded_code; rh_graded_degrees; RH_GRADED_DEG_CODE;
    RING_CARRIER_SUBRING_GENERATED_SUBSET; RING_MUL; RING_PRODUCT]);;

let RH_GRADED_TRANSFORM_WORD_CODE_INJ = prove
 (`!(Xs:idx->bool) Is N d d' w w'.
        FINITE Xs /\ FINITE Is /\
        d IN rh_graded_degs Xs Is /\ d' IN rh_graded_degs Xs Is /\
        w IN rh_graded_word rh_graded_deg_add N d /\
        w' IN rh_graded_word rh_graded_deg_add N d' /\
        rh_graded_word_code Xs Is N w = rh_graded_word_code Xs Is N w'
        ==> w = w' /\ d = d'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `w:num->(idx->num)#(idx->num) = w'` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_CODE]; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[rh_graded_word; IN_ELIM_THM] THEN MESON_TAC[]);;

let RH_GRADED_TRANSFORM_CODES_WORD = prove
 (`!(a:(A)rh_graded) N D0 c.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        D0 SUBSET rh_graded_degrees a /\
        c IN ixpow (IMAGE (rh_graded_code a) D0) N
        ==> ?w d. d IN rh_graded_degrees a /\
                  w IN rh_graded_word rh_graded_deg_add N d /\
                  c = rh_graded_word_code (rh_graded_x a) (rh_graded_i a) N w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ixpow; TR_BASIC_IN_IXPI; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:num->idx` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_IMAGE] o check (is_forall o concl)) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `del:num->(idx->num)#(idx->num)`) THEN
  ABBREV_TAC `w = \i:num. if i < N then (del:num->(idx->num)#(idx->num)) i
                          else rh_graded_deg_zero` THEN
  MAP_EVERY EXISTS_TAC
   [`w:num->(idx->num)#(idx->num)`;
    `iterate rh_graded_deg_add {i:num | i < N} (w:num->(idx->num)#(idx->num))`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_graded_degrees] THEN
    MATCH_MP_TAC RH_GRADED_TRANSFORM_ITERATE_IN THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_graded_degrees];
    REWRITE_TAC[rh_graded_word; IN_ELIM_THM; RH_GRADED_DEG_ADD_MONOIDAL] THEN
    EXPAND_TAC "w" THEN SIMP_TAC[GSYM NOT_LE; rh_graded_deg_zero];
    ASM_REWRITE_TAC[rh_graded_word_code] THEN
    SIMP_TAC[TR_BASIC_IXFUN_EQ; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_graded_code]]);;

let RH_GRADED_TRANSFORM_IXFUN_EQ_IXAPP = prove
 (`!(J:B->bool) A x f.
        FINITE J /\ x IN ixpi J A /\ (!i. i IN J ==> f i = ixapp J x i)
        ==> ixfun J f = x`,
  ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ]);;

let RH_GRADED_TRANSFORM_IXPAIR_EXT = prove
 (`!p q. ixpair (ixfst p) (ixsnd p) = p /\ ixpair (ixfst q) (ixsnd q) = q /\
         ixfst p = ixfst q /\ ixsnd p = ixsnd q
         ==> p = q`,
  MESON_TAC[]);;

let RH_GRADED_TRANSFORM_SUM_DEG = prove
 (`!(b:(A)rh_graded) TR m n e z.
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        e IN rh_graded_degrees b /\ z IN rh_graded_transform_extra b TR m n e
        ==> iterate rh_graded_deg_add {i | i < m * n}
                    (rh_graded_transform_deg b m n z) =
            ((\x. m * FST e x),(\i. m * SND e i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(INST_TYPE [`:idx`,`:X`; `:idx`,`:I`]
                   RH_GRADED_DEG_ADD_MONOIDAL))) THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
    [MATCH_MP RH_GRADED_TRANSFORM_ITERATE_BLOCKS th]) THEN
  REWRITE_TAC[GSYM RH_GRADED_TRANSFORM_ITERATE_CONST] THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP ITERATE_EQ th)) THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_EXTRA_WORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `iterate rh_graded_deg_add {i:num | i < n} (w:num->(idx->num)#(idx->num))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP ITERATE_EQ th)) THEN
    ASM_SMT_TAC[RH_GRADED_TRANSFORM_DEG_LETTER];
    UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add n (e:(idx->num)#(idx->num))` THEN
    SIMP_TAC[rh_graded_word; IN_ELIM_THM]]);;

let rh_graded_transform_output = new_definition
 `rh_graded_transform_output (k:A ring) (b:(A)rh_graded)
     (TR:(A)rh_graded_transform) (m:num) (n:num)
     (e:(idx->num)#(idx->num)) =
    \y. ring_product k {i | i < m * n}
          (\i. if rh_graded_transform_g TR (ixapp {j | j < m * n} (ixfst y) i) =
                  ixapp {j | j < m * n} (ixsnd (ixsnd y)) i
               then rh_graded_coeff b (ixapp {j | j < m * n} (ixfst y) i)
                      (rh_graded_transform_deg b m n (ixsnd y) i)
               else ring_0 k)`;;

let rh_graded_transform_term = new_definition
 `rh_graded_transform_term (k:A ring) (a:(A)rh_graded) (b:(A)rh_graded)
     (TR:(A)rh_graded_transform) (m:num) (n:num) (z:idx) (i:num) (l:idx)
     (d:(idx->num)#(idx->num)) =
    ring_mul k (rh_graded_coeff a l d)
      (rh_graded_transform_u TR l d (rh_graded_transform_deg b m n z i)
         (ixapp {j | j < m * n} (ixsnd z) i))`;;

let rh_graded_transform_piece = new_definition
 `rh_graded_transform_piece (k:A ring) (a:(A)rh_graded) (b:(A)rh_graded)
     (TR:(A)rh_graded_transform) (m:num) (n:num)
     (e:(idx->num)#(idx->num)) (d:(idx->num)#(idx->num)) =
    \y. ring_sum k
          (rh_graded_indices (rh_graded_l a) (rh_graded_x a) (rh_graded_i a)
                             (m * n) d)
          (\x. if (!i. i < m * n
                       ==> rh_graded_transform_f TR
                             (ixapp {j | j < m * n} (ixfst x) i) =
                           ixapp {j | j < m * n} (ixfst y) i)
               then ring_product k {i | i < m * n}
                      (\i. rh_graded_transform_term k a b TR m n (ixsnd y) i
                             (ixapp {j | j < m * n} (ixfst x) i)
                             (rh_graded_decode a
                                (ixapp {j | j < m * n} (ixsnd x) i)))
               else ring_0 k)`;;

let rh_graded_transform_live = new_definition
 `rh_graded_transform_live (k:A ring) (a:(A)rh_graded) (b:(A)rh_graded)
     (TR:(A)rh_graded_transform) (m:num) (n:num)
     (e:(idx->num)#(idx->num)) (d:(idx->num)#(idx->num)) <=>
    ?z x. z IN rh_graded_transform_extra b TR m n e /\
          x IN rh_graded_indices (rh_graded_l a) (rh_graded_x a)
                                 (rh_graded_i a) (m * n) d /\
          !i. i < m * n
              ==> ~(rh_graded_transform_term k a b TR m n z i
                      (ixapp {j | j < m * n} (ixfst x) i)
                      (rh_graded_decode a (ixapp {j | j < m * n} (ixsnd x) i)) =
                    ring_0 k)`;;

let RH_GRADED_TRANSFORM_NSUM_GE = prove
 (`!(f:K->num) s x. FINITE s /\ x IN s ==> f x <= nsum s f`,
  ASM_SMT_TAC[NSUM_DELETE]);;

let RH_GRADED_TRANSFORM_TERM_IN = prove
 (`!(k:A ring) v a b eta_r TR m n e z i l d.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ z IN rh_graded_transform_extra b TR m n e /\
        i < m * n /\ l IN rh_graded_l a /\ d IN rh_graded_degrees a
        ==> rh_graded_transform_term k a b TR m n z i l d IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  REWRITE_TAC[rh_graded_transform_term] THEN MATCH_MP_TAC RING_MUL THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_graded; rh_graded_degrees];
    MATCH_MP_TAC RH_GRADED_TRANSFORM_U_IN THEN
    MAP_EVERY EXISTS_TAC [`v:A->real`; `a:(A)rh_graded`; `b:(A)rh_graded`;
                          `eta_r:real`] THEN
    ASM_SIMP_TAC[RH_GRADED_TRANSFORM_DEG_IN] THEN
    MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_EXTRA_COPY) THEN
    ASM_SMT_TAC[IN_IMAGE; rh_graded_transform]]);;

let RH_GRADED_TRANSFORM_SUPPORT = prove
 (`!(k:A ring) v a b eta_r TR m n e z.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ z IN rh_graded_transform_extra b TR m n e
        ==> ?D0. FINITE D0 /\ D0 SUBSET rh_graded_degrees a /\
                 !i l d. i < m * n /\ l IN rh_graded_l a /\
                         d IN rh_graded_degrees a /\
                         ~(rh_graded_transform_term k a b TR m n z i l d = ring_0 k)
                         ==> d IN D0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  EXISTS_TAC
   `{d | d IN rh_graded_degrees (a:(A)rh_graded) /\
         ?i l. i < m * n /\ l IN rh_graded_l a /\
               ~(rh_graded_transform_term (k:A ring) a b TR m n z i l d = ring_0 k)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\(i,l). {d | d IN rh_graded_degrees (a:(A)rh_graded) /\
                    ~(rh_graded_transform_term (k:A ring) a b TR m n z i l d =
                      ring_0 k)})
                  ({i:num | i < m * n} CROSS rh_graded_l a))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
        REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`i:num`; `l:idx`] THEN STRIP_TAC THEN
        REWRITE_TAC[rh_graded_transform_term] THEN
        FIRST_ASSUM(MATCH_MP_TAC o el 7 o CONJUNCTS o
                    REWRITE_RULE[rh_graded_transform]) THEN
        ASM_SIMP_TAC[RH_GRADED_TRANSFORM_DEG_IN] THEN
        MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_EXTRA_COPY) THEN
        ASM_SMT_TAC[IN_IMAGE; rh_graded_transform]];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `d:(idx->num)#(idx->num)` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `l:idx` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `(i:num,l:idx)` THEN ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let RH_GRADED_TRANSFORM_FACTOR = prove
 (`!(k:A ring) v a b eta_r TR m n e z D0 l' i.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ z IN rh_graded_transform_extra b TR m n e /\
        D0 SUBSET rh_graded_degrees a /\
        (!i l d. i < m * n /\ l IN rh_graded_l a /\ d IN rh_graded_degrees a /\
                 ~(rh_graded_transform_term k a b TR m n z i l d = ring_0 k)
                 ==> d IN D0) /\
        i < m * n /\ l' IN rh_graded_l b
        ==> (if rh_graded_transform_g TR l' = ixapp {j | j < m * n} (ixsnd z) i
             then rh_graded_coeff b l' (rh_graded_transform_deg b m n z i)
             else ring_0 k) =
            ring_sum k (rh_graded_l a)
              (\l. ring_sum k (IMAGE (rh_graded_code a) D0)
                     (\c. if rh_graded_transform_f TR l = l'
                          then rh_graded_transform_term k a b TR m n z i l
                                 (rh_graded_decode a c)
                          else ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  FIRST_ASSUM(MP_TAC o SPECL
    [`l':idx`; `rh_graded_transform_deg (b:(A)rh_graded) m n z i`;
     `ixapp {j:num | j < m * n} (ixsnd z) i`] o el 8 o CONJUNCTS o
    REWRITE_RULE[rh_graded_transform]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_GRADED_TRANSFORM_DEG_IN] THEN
    MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_EXTRA_COPY) THEN
    ASM_SMT_TAC[IN_IMAGE; rh_graded_transform];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_SUM_0] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k D0
      (\d. rh_graded_transform_term (k:A ring) a b TR m n z i l d)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_graded_transform_term] THEN
    ASM_SMT_TAC[RING_SUM_SUPERSET; rh_graded_transform_term];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; RH_GRADED_TRANSFORM_DECODE_CODE; RING_SUM_EQ; o_THM]);;

let RH_GRADED_TRANSFORM_PRODUCT_SUMS = prove
 (`!(k:A ring) (J:B->bool) La DC (G:B->idx->idx->A).
        FINITE J /\ FINITE La /\ FINITE DC /\
        (!i l c. i IN J /\ l IN La /\ c IN DC ==> G i l c IN ring_carrier k)
        ==> ring_product k J (\i. ring_sum k La (\l. ring_sum k DC (\c. G i l c))) =
            ring_sum k (ixprod (ixpi J (\i. La)) (ixpi J (\i. DC)))
              (\x. ring_product k J
                     (\i. G i (ixapp J (ixfst x) i) (ixapp J (ixsnd x) i)))`,
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI; RING_SUM; TR_TENSOR_LAYOUT_RING_SUM_IXPROD;
    TR_BASIC_FINITE_IXPI; RING_PRODUCT; TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IN_IXPI]);;

let RH_GRADED_TRANSFORM_PRODUCT_COND = prove
 (`!(k:A ring) (J:B->bool) P h.
        FINITE J
        ==> ring_product k J (\i. if P i then h i else ring_0 k) =
            if (!i. i IN J ==> P i) then ring_product k J h else ring_0 k`,
  ASM_SMT_TAC[RING_PRODUCT_EQ; RING_PRODUCT_ZERO]);;

let RH_GRADED_TRANSFORM_COND_PRODUCT_NZ = prove
 (`!(k:A ring) C N (h:num->A).
        ~((if C then ring_product k {i | i < N} h else ring_0 k) = ring_0 k)
        ==> C /\ !i. i < N ==> ~(h i = ring_0 k)`,
  ASM_SMT_TAC[RING_PRODUCT_ZERO; FINITE_NUMSEG_LT]);;

let RH_GRADED_TRANSFORM_RING_SUM_SUPPORT_EQ = prove
 (`!(r:A ring) (f:K->A) g s t.
        (!x. f x = g x) /\ (!x. ~(f x = ring_0 r) ==> (x IN s <=> x IN t))
        ==> ring_sum r s f = ring_sum r t g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:K->A) = f` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM RING_SUM_SUPPORT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let RH_GRADED_TRANSFORM_LIVE = prove
 (`!(k:A ring) v a b eta_r TR m n e d.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ d IN rh_graded_degrees a /\
        (?y. y IN rh_graded_transform_dst b TR m n e /\
             ~(rh_graded_transform_piece k a b TR m n e d y = ring_0 k))
        ==> rh_graded_transform_live k a b TR m n e d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:idx` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))) THEN
  REWRITE_TAC[rh_graded_transform_live; rh_graded_transform_piece] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ixsnd y IN rh_graded_transform_extra (b:(A)rh_graded) TR m n e`
  (fun th -> EXISTS_TAC `ixsnd y` THEN REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[rh_graded_transform_dst; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `x:idx` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:idx`) THEN
  ASM_SIMP_TAC[NOT_FORALL_THM; NOT_IMP; RING_PRODUCT_ZERO; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

let RH_GRADED_TRANSFORM_SCORE = prove
 (`!(k:A ring) v a b eta_r TR m n e d.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\ d IN rh_graded_degrees a /\
        rh_graded_transform_live k a b TR m n e d
        ==> &m * rh_graded_score b e <=
            rh_graded_score a d + &(m * n) * eta_r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[rh_graded_transform_live]) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:idx` (X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC)) THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `m * n:num`; `d:(idx->num)#(idx->num)`; `x:idx`]
         RH_GRADED_TRANSFORM_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  MP_TAC(INST_TYPE [`:num`,`:K`] (ISPECL [`k:A ring`; `b:(A)rh_graded`]
         RH_GRADED_TRANSFORM_SCORE_ITERATE)) THEN
  MP_TAC(INST_TYPE [`:num`,`:K`] (SPEC_ALL RH_GRADED_TRANSFORM_SCORE_ITERATE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&m * rh_graded_score (b:(A)rh_graded) e =
    sum {i:num | i < m * n}
        (\i. rh_graded_score b (rh_graded_transform_deg b m n z i))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `{j:num | j < m}`) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o SPEC `\j:num. (e:(idx->num)#(idx->num))`) THEN
    ASM_REWRITE_TAC[RH_GRADED_TRANSFORM_ITERATE_CONST] THEN
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    FIRST_ASSUM(MP_TAC o SPEC `{i:num | i < m * n}`) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[RH_GRADED_TRANSFORM_SUM_DEG; RH_GRADED_TRANSFORM_DEG_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_graded_score (a:(A)rh_graded) d =
    sum {i:num | i < m * n} (\i. rh_graded_score a (w i))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `{i:num | i < m * n}` o
      check (fun th -> can (find_term ((=) `a:(A)rh_graded`)) (concl th) &&
                       is_forall (concl th))) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o SPEC `w:num->(idx->num)#(idx->num)`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `iterate rh_graded_deg_add {i:num | i < m * n}
                    (w:num->(idx->num)#(idx->num)) = d`
    (fun th -> SIMP_TAC[th]) THEN
    UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add (m * n)
                   (d:(idx->num)#(idx->num))` THEN
    SIMP_TAC[rh_graded_word; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(m * n) * eta_r = sum {i:num | i < m * n} (\i. eta_r)` SUBST1_TAC THENL
   [SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]; ALL_TAC] THEN
  SIMP_TAC[GSYM SUM_ADD; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o el 9 o CONJUNCTS o REWRITE_RULE[rh_graded_transform]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `ixapp {j:num | j < m * n} (ixfst x) i` THEN
  EXISTS_TAC `ixapp {j:num | j < m * n} (ixsnd z) i` THEN
  ASM_SIMP_TAC[RH_GRADED_TRANSFORM_DEG_IN] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL RH_GRADED_TRANSFORM_EXTRA_COPY) THEN
    ASM_SMT_TAC[IN_IMAGE; rh_graded_transform];
    ASM_SMT_TAC[rh_graded_transform_term]]);;

let RH_GRADED_TRANSFORM_BOUND = prove
 (`!(k:A ring) v a b eta_r TR e.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b
        ==> ?D. D IN rh_graded_degrees a /\
                !m n d. d IN rh_graded_degrees a /\
                        rh_graded_transform_live k a b TR m n e d
                        ==> (!x. FST d x <= (m * n) * FST D x) /\
                            (!i. SND d i <= (m * n) * SND D i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  ABBREV_TAC
   `E = {e':(idx->num)#(idx->num) |
           e' IN rh_graded_degrees (b:(A)rh_graded) /\
           (!x. FST e' x <= FST (e:(idx->num)#(idx->num)) x) /\
           (!i. SND e' i <= SND e i)}` THEN
  SUBGOAL_THEN `FINITE (E:(idx->num)#(idx->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:idx->num | IMAGE f (rh_graded_x (b:(A)rh_graded)) SUBSET
                      {p | p <= nsum (rh_graded_x b)
                                     (FST (e:(idx->num)#(idx->num)))} /\
                    {x | ~(f x = (\x:idx. 0) x)} SUBSET rh_graded_x b} CROSS
      {g:idx->num | IMAGE g (rh_graded_i b) SUBSET
                      {p | p <= nsum (rh_graded_i b) (SND e)} /\
                    {i | ~(g i = (\i:idx. 0) i)} SUBSET rh_graded_i b}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CROSS; FINITE_RESTRICTED_FUNSPACE; FINITE_NUMSEG_LE];
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                  FORALL_IN_IMAGE; rh_graded_degrees; rh_graded_degs] THEN
      ASM_SMT_TAC[RH_GRADED_TRANSFORM_NSUM_GE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {d:(idx->num)#(idx->num) |
           d IN rh_graded_degrees (a:(A)rh_graded) /\
           ?l e' j. l IN rh_graded_l a /\ e' IN E /\
                    j IN IMAGE (rh_graded_transform_g (TR:(A)rh_graded_transform))
                               (rh_graded_l (b:(A)rh_graded)) /\
                    ~(ring_mul (k:A ring) (rh_graded_coeff a l d)
                        (rh_graded_transform_u TR l d e' j) = ring_0 k)}` THEN
  SUBGOAL_THEN `FINITE (S:(idx->num)#(idx->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\(l,e',j). {d | d IN rh_graded_degrees (a:(A)rh_graded) /\
                       ~(ring_mul (k:A ring) (rh_graded_coeff a l d)
                           (rh_graded_transform_u (TR:(A)rh_graded_transform)
                              l d e' j) = ring_0 k)})
                (rh_graded_l a CROSS
                 ((E:(idx->num)#(idx->num)->bool) CROSS
                  IMAGE (rh_graded_transform_g TR) (rh_graded_l (b:(A)rh_graded)))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_CROSS; FINITE_IMAGE];
        REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
        MAP_EVERY X_GEN_TAC [`l:idx`; `f1:idx->num`; `f2:idx->num`; `j:idx`] THEN
        STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o el 7 o CONJUNCTS o
                    REWRITE_RULE[rh_graded_transform]) THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `(f1:idx->num,f2:idx->num) IN (E:(idx->num)#(idx->num)->bool)` THEN
          EXPAND_TAC "E" THEN SIMP_TAC[IN_ELIM_THM];
          ASM_SMT_TAC[IN_IMAGE; rh_graded_transform]]];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `d:(idx->num)#(idx->num)` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `l:idx` (X_CHOOSE_THEN `e':(idx->num)#(idx->num)`
         (X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `(l:idx,(e':(idx->num)#(idx->num),j:idx))` THEN
      ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM]];
    ALL_TAC] THEN
  EXISTS_TAC `((\x. nsum S (\d:(idx->num)#(idx->num). FST d x)),
               (\i. nsum S (\d:(idx->num)#(idx->num). SND d i)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_graded_degrees; rh_graded_degs; IN_ELIM_THM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
    EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[IN_ELIM_THM; rh_graded_degrees; rh_graded_degs];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[rh_graded_transform_live]) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:idx` (X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `m * n:num`; `d:(idx->num)#(idx->num)`; `x:idx`]
         RH_GRADED_TRANSFORM_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < m * n ==> (w:num->(idx->num)#(idx->num)) i IN S`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ixapp {j:num | j < m * n} (ixfst x) i`;
      `rh_graded_transform_deg (b:(A)rh_graded) m n z i`;
      `ixapp {j:num | j < m * n} (ixsnd z) i`] THEN
    ASM_SIMP_TAC[RH_GRADED_TRANSFORM_EXTRA_COPY] THEN CONJ_TAC THENL
     [EXPAND_TAC "E" THEN ASM_SMT_TAC[RH_GRADED_TRANSFORM_DEG_IN];
      ASM_SMT_TAC[rh_graded_transform_term]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d = iterate rh_graded_deg_add {i:num | i < m * n}
          (w:num->(idx->num)#(idx->num))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `w IN rh_graded_word rh_graded_deg_add (m * n)
                   (d:(idx->num)#(idx->num))` THEN
    SIMP_TAC[rh_graded_word; IN_ELIM_THM];
    ALL_TAC] THEN
  SIMP_TAC[RH_GRADED_TRANSFORM_ITERATE_COMPONENTS; FINITE_NUMSEG_LT] THEN
  CONJ_TAC THEN X_GEN_TAC `y:idx` THENL
   [TRANS_TAC LE_TRANS
     `nsum {i:num | i < m * n} (\i. nsum S (\d:(idx->num)#(idx->num). FST d y))`;
    TRANS_TAC LE_TRANS
     `nsum {i:num | i < m * n} (\i. nsum S (\d:(idx->num)#(idx->num). SND d y))`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NSUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
     X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     (MATCH_MP_TAC(BETA_RULE(ISPECL [`\d:(idx->num)#(idx->num). FST d (y:idx)`]
                    RH_GRADED_TRANSFORM_NSUM_GE)) ORELSE
      MATCH_MP_TAC(BETA_RULE(ISPECL [`\d:(idx->num)#(idx->num). SND d (y:idx)`]
                    RH_GRADED_TRANSFORM_NSUM_GE)));
     SIMP_TAC[NSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]) THEN
  ASM_SIMP_TAC[]);;

let RH_GRADED_TRANSFORM_OUTPUT_EQ_SUM = prove
 (`!(k:A ring) v a b eta_r TR m n e t.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b /\
        FINITE t /\ t SUBSET rh_graded_degrees a /\
        (!d. d IN rh_graded_degrees a /\
             rh_graded_transform_live k a b TR m n e d ==> d IN t)
        ==> !y. y IN rh_graded_transform_dst b TR m n e
                ==> rh_graded_transform_output k b TR m n e y =
                    ring_sum k t (\d. rh_graded_transform_piece k a b TR m n e d y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  UNDISCH_TAC `y IN rh_graded_transform_dst (b:(A)rh_graded) TR m n e` THEN
  REWRITE_TAC[rh_graded_transform_dst] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->real`; `a:(A)rh_graded`; `b:(A)rh_graded`;
                `eta_r:real`; `TR:(A)rh_graded_transform`; `m:num`; `n:num`;
                `e:(idx->num)#(idx->num)`; `ixsnd y`] RH_GRADED_TRANSFORM_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D0:(idx->num)#(idx->num)->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[rh_graded_transform_output] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {i:num | i < m * n}
      (\i. ring_sum k (rh_graded_l (a:(A)rh_graded))
         (\l. ring_sum k (IMAGE (rh_graded_code a) D0)
            (\c. if rh_graded_transform_f (TR:(A)rh_graded_transform) l =
                    ixapp {j:num | j < m * n} (ixfst y) i
                 then rh_graded_transform_term (k:A ring) a b TR m n (ixsnd y) i l
                        (rh_graded_decode a c)
                 else ring_0 k)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_GRADED_TRANSFORM_FACTOR THEN
    MAP_EVERY EXISTS_TAC [`v:A->real`; `eta_r:real`; `e:(idx->num)#(idx->num)`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_GRADED_TRANSFORM_PRODUCT_SUMS o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_0; RH_GRADED_TRANSFORM_TERM_IN; IN_IMAGE; RH_GRADED_TRANSFORM_DECODE_CODE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_graded_transform_piece] THEN
  SIMP_TAC[RH_GRADED_TRANSFORM_PRODUCT_COND; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_UNIONS_PAIRWISE_DISJOINT o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_GRADED_TRANSFORM_FINITE_INDICES];
      REWRITE_TAC[pairwise; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[RH_GRADED_TRANSFORM_INDICES_LETTER; RH_GRADED_TRANSFORM_WORD_CODE_INJ;
        rh_graded_degrees]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_GRADED_TRANSFORM_RING_SUM_SUPPORT_EQ THEN CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN REFL_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN BETA_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE o MATCH_MP RH_GRADED_TRANSFORM_COND_PRODUCT_NZ) THEN
  EQ_TAC THEN DISCH_TAC THENL
  [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `m * n:num`; `D0:(idx->num)#(idx->num)->bool`;
                `ixsnd x`] RH_GRADED_TRANSFORM_CODES_WORD) THEN
  ASM_SMT_TAC[IN_UNIONS; rh_graded_transform_live; rh_graded_indices; TR_BASIC_IXPAIR_IN_IXPROD;
    ixpow; rh_graded_word_codes; FUN_IN_IMAGE];
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "UNIONS")) (concl th))) THEN
  REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:idx->bool` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:(idx->num)#(idx->num)` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `d IN rh_graded_degrees (a:(A)rh_graded)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:(A)rh_graded`; `m * n:num`; `d:(idx->num)#(idx->num)`; `x:idx`]
         RH_GRADED_TRANSFORM_INDICES_LETTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->(idx->num)#(idx->num)` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `x IN rh_graded_indices (rh_graded_l (a:(A)rh_graded)) (rh_graded_x a)
                                      (rh_graded_i a) (m * n) d` THEN
  REWRITE_TAC[rh_graded_indices] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  UNDISCH_THEN `ixpair (ixfst x) (ixsnd x) = x` (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXPROD; GSYM ixpow] THEN
  REWRITE_TAC[rh_graded_word_code; ixpow] THEN
  SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_graded_code; FUN_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Comparing the expanded output with the target tensor power.               *)
(* ------------------------------------------------------------------------- *)

let rh_graded_transform_attach = new_definition
 `rh_graded_transform_attach (TR:(A)rh_graded_transform) (m:num) (n:num)
                             (x:idx) =
    ixpair
      (ixfun {i | i < m * n}
         (\i. ixapp {k | k < n} (ixfst (ixapp {j | j < m} x (i DIV n)))
                    (i MOD n)))
      (ixpair (ixfun {j | j < m} (\j. ixsnd (ixapp {j | j < m} x j)))
              (ixfun {i | i < m * n}
                 (\i. rh_graded_transform_g TR
                        (ixapp {k | k < n}
                           (ixfst (ixapp {j | j < m} x (i DIV n))) (i MOD n)))))`;;

let RH_GRADED_TRANSFORM_ATTACH_INJECTIVE = prove
 (`!(b:(A)rh_graded) (TR:(A)rh_graded_transform) m n e x y.
        FINITE (rh_graded_x b) /\ FINITE (rh_graded_i b) /\
        x IN ixpow (rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                      (rh_graded_i b) n e) m /\
        y IN ixpow (rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                      (rh_graded_i b) n e) m /\
        rh_graded_transform_attach TR m n x = rh_graded_transform_attach TR m n y
        ==> x = y`,
  REPEAT GEN_TAC THEN SIMP_TAC[rh_graded_transform_attach; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ;
    FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lab") (CONJUNCTS_THEN2 (LABEL_TAC "wrd")
        (K ALL_TAC))))))) THEN
  MATCH_MP_TAC(ISPECL
    [`{j:num | j < m}`;
     `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n e`;
     `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n e`] TR_BASIC_IXPI_EXT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < m}`;
     `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n e`; `x:idx`; `j:num`]
     TR_BASIC_IXAPP_IN_IXPI) THEN
  MP_TAC(ISPECL [`{j:num | j < m}`;
     `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n e`; `y:idx`; `j:num`]
     TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
  REWRITE_TAC[rh_graded_indices] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  MATCH_MP_TAC RH_GRADED_TRANSFORM_IXPAIR_EXT THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ISPECL
    [`{k:num | k < n}`; `\k:num. rh_graded_l (b:(A)rh_graded)`;
     `\k:num. rh_graded_l (b:(A)rh_graded)`] TR_BASIC_IXPI_EXT) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REMOVE_THEN "lab" (MP_TAC o SPEC `n * j + i:num`) THEN
  ASM_SIMP_TAC[RH_GRADED_TRANSFORM_BLOCK_LT; RH_GRADED_TRANSFORM_BLOCK_SPLIT]);;

let RH_GRADED_TRANSFORM_OUTPUT_ATTACH = prove
 (`!(k:A ring) b TR m n e x.
        rh_graded k b /\ e IN rh_graded_degrees b /\
        x IN ixpow (rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                      (rh_graded_i b) n e) m
        ==> rh_graded_transform_output k b TR m n e
              (rh_graded_transform_attach TR m n x) =
            tr_tensor_tpow k (rh_graded_sector k b n e) m x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_transform_output; tr_tensor_tpow; tr_tensor_tpi; rh_graded_sector;
    rh_graded_transform_attach; TR_BASIC_IXPAIR; RH_GRADED_TRANSFORM_RING_PRODUCT_BLOCKS] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM; RH_GRADED_TRANSFORM_BLOCK_LT;
    RH_GRADED_TRANSFORM_BLOCK_SPLIT; rh_graded_transform_deg; TR_BASIC_IXPAIR]);;

let RH_GRADED_TRANSFORM_MEM_RANGE_ATTACH = prove
 (`!(k:A ring) b TR m n e y.
        rh_graded k b /\ e IN rh_graded_degrees b /\
        y IN rh_graded_transform_dst b TR m n e /\
        ~(rh_graded_transform_output k b TR m n e y = ring_0 k)
        ==> y IN IMAGE (rh_graded_transform_attach TR m n)
                       (ixpow (rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                                 (rh_graded_i b) n e) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:num. i < m * n
        ==> rh_graded_transform_g (TR:(A)rh_graded_transform)
              (ixapp {j:num | j < m * n} (ixfst y) i) =
            ixapp {j:num | j < m * n} (ixsnd (ixsnd y)) i`
  (LABEL_TAC "g") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[rh_graded_transform_output] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC `y IN rh_graded_transform_dst (b:(A)rh_graded) TR m n e` THEN
  REWRITE_TAC[rh_graded_transform_dst; rh_graded_transform_extra] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ixfun {j:num | j < m}
      (\j. ixpair (ixfun {k:num | k < n}
                     (\k. ixapp {i:num | i < m * n} (ixfst y) (n * j + k)))
                  (ixapp {j:num | j < m} (ixfst (ixsnd y)) j))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_graded_transform_attach] THEN
    MATCH_MP_TAC(MESON[]
     `!q a b c. ixpair (ixfst q) (ixpair (ixfst (ixsnd q)) (ixsnd (ixsnd q))) = q /\
                a = ixfst q /\ b = ixfst (ixsnd q) /\ c = ixsnd (ixsnd q)
                ==> q = ixpair a (ixpair b c)`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RH_GRADED_TRANSFORM_IXFUN_EQ_IXAPP THENL
     [EXISTS_TAC `\i:num. rh_graded_l (b:(A)rh_graded)`;
      EXISTS_TAC `\j:num. rh_graded_word_codes (rh_graded_x (b:(A)rh_graded))
                            (rh_graded_i b) n e`;
      EXISTS_TAC `\i:num. IMAGE (rh_graded_transform_g (TR:(A)rh_graded_transform))
                                (rh_graded_l (b:(A)rh_graded))`] THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRY(FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_GRADED_TRANSFORM_BLOCK_DIVMOD)) THEN
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 TR_BASIC_IXPAIR];
    SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[rh_graded_indices; TR_BASIC_IXPAIR_IN_IXPROD] THEN CONJ_TAC THENL
     [SIMP_TAC[ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
        RH_GRADED_TRANSFORM_BLOCK_LT; GSYM ixpow];
      ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM ixpow]]]);;

let rh_graded_transform_extra_layout = new_definition
 `rh_graded_transform_extra_layout (b:(A)rh_graded)
     (TR:(A)rh_graded_transform) (m:num) (n:num)
     (e:(idx->num)#(idx->num)) =
    tr_tensor_layout_prod
      (tr_tensor_layout_pow (rh_graded_word_layout b n e) m)
      (tr_tensor_layout_atom (rh_graded_transform_s TR)
         (ixpow (IMAGE (rh_graded_transform_g TR) (rh_graded_l b)) (m * n)))`;;

let rh_graded_transform_dst_view = new_definition
 `rh_graded_transform_dst_view (b:(A)rh_graded) (TR:(A)rh_graded_transform)
                               (m:num) (n:num) (e:(idx->num)#(idx->num)) =
    rh_view_prod (rh_view_pow (rh_graded_transform_b TR) (m * n))
      (tr_tensor_layout_view (rh_graded_transform_extra_layout b TR m n e))`;;

let RH_GRADED_TRANSFORM_SECTOR_VIEW_LE = prove
 (`!(k:A ring) v a b eta_r TR m n e.
        rh_graded k a /\ rh_graded k b /\ rh_graded_transform k v a b eta_r TR /\
        e IN rh_graded_degrees b
        ==> rh_view_le (rh_view_pow (rh_graded_sector_view b n e) m)
              (rh_view_comap
                 (ixpow (rh_graded_indices (rh_graded_l b) (rh_graded_x b)
                                           (rh_graded_i b) n e) m)
                 (rh_graded_transform_dst_view b TR m n e)
                 (rh_graded_transform_attach TR m n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  IMP_RES_THEN STRIP_ASSUME_TAC RH_GRADED_FINITE THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o REWRITE_RULE[rh_graded_transform]) THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_SUP; RH_VIEW_REL_COPY] THEN
  DISCH_THEN(LABEL_TAC "hl") THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_EQ; RH_VIEW_REL_COMAP] THEN
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[rh_graded_transform_dst_view; rh_graded_transform_attach; RH_VIEW_REL_PROD_PAIR;
    TR_TENSOR_LAYOUT_REL_VIEW; rh_graded_transform_extra_layout; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
    RH_VIEW_REL_POW; tr_tensor_layout_pow; TR_TENSOR_LAYOUT_REL_PI_FUN; FINITE_NUMSEG_LT;
    TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXPOW; FINITE_IMAGE; IN_ELIM_THM;
    TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_carrier
      (rh_view_prod (rh_view_pow (rh_view_center (rh_graded_label (b:(A)rh_graded))) n)
                    (tr_tensor_layout_view (rh_graded_word_layout b n e))) =
    rh_graded_indices (rh_graded_l b) (rh_graded_x b) (rh_graded_i b) n e`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; RH_VIEW_REL_CENTER;
                 TR_TENSOR_LAYOUT_REL_VIEW; RH_GRADED_WORD_LAYOUT_FMT;
                 rh_graded_indices; rh_graded_l];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{j:num | j < m}`;
     `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n e`; `x:idx`; `j:num`]
     TR_BASIC_IXAPP_IN_IXPI) THEN
  MP_TAC(ISPECL [`{j:num | j < m}`;
     `\j:num. rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                                (rh_graded_i b) n e`; `y:idx`; `j:num`]
     TR_BASIC_IXAPP_IN_IXPI) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(MATCH_MP TR_BASIC_IXPROD_FST_SND
     (REWRITE_RULE[rh_graded_indices] (ASSUME t))))
   [`ixapp {j:num | j < m} x j IN
       rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                         (rh_graded_i b) n e`;
    `ixapp {j:num | j < m} y j IN
       rh_graded_indices (rh_graded_l (b:(A)rh_graded)) (rh_graded_x b)
                         (rh_graded_i b) n e`] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_POW; TR_TENSOR_LAYOUT_REL_VIEW;
    CONJUNCT1(SPEC_ALL RH_VIEW_REL_CENTER); RH_GRADED_WORD_LAYOUT_FMT; GSYM rh_graded_l;
    GSYM rh_graded_indices] THEN
  X_GEN_TAC `kk:num` THEN DISCH_TAC THEN
  REMOVE_THEN "hl" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n * j + kk:num` o check (fun th ->
      is_forall (concl th) &&
      can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "rh_graded_transform_b")) (concl th))) THEN
    ASM_SIMP_TAC[RH_GRADED_TRANSFORM_BLOCK_LT; RH_GRADED_TRANSFORM_BLOCK_SPLIT];
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM];
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT; GSYM ixpow; IN_ELIM_THM];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp (concl th) &&
      can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "rh_graded_transform_s")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n * j + kk:num`) THEN
    ASM_SIMP_TAC[RH_GRADED_TRANSFORM_BLOCK_LT; RH_GRADED_TRANSFORM_BLOCK_SPLIT]]);;

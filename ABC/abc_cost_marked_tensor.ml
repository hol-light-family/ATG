(* ========================================================================= *)
(* The tensor with one distinguished position (sections 11.3 and 12 of the   *)
(* abc paper). The layout abc_cost_wave L M m has the distinguished          *)
(* position as an extra index at site M and m copies of L; the marked        *)
(* tensor is the product over the m positions of C at the distinguished      *)
(* one and U elsewhere.                                                      *)
(*                                                                           *)
(*   abc_cost_wave L M m                 the layout                          *)
(*   abc_cost_marked_tensor k m U C      the marked tensor                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The format of abc_cost_wave L M m is ixprod (ixnums m)                  *)
(*   (ixpow (tr_tensor_layout_fmt L) m) (ABC_COST_WAVE_FMT); the position    *)
(*   kk < m is the code Ixn kk, the word x:num->idx is                       *)
(*   ixfun {i | i < m} x.                                                    *)
(* - The coefficients are in a ring k:A ring (the users have fields, rings   *)
(*   of integers and integer_mod_ring p), and U C:idx->A. The marked         *)
(*   tensor is defined at every code z, with the product over the numbers    *)
(*   j < m of the factor at ixapp {i | i < m} (ixsnd z) j;                   *)
(*   ABC_COST_MARKED_TENSOR_APPLY evaluates it on codes.                     *)
(* - The lemmas hold on the format, with the hypothesis that U and C have    *)
(*   values in ring_carrier k on the format X of the inner layout            *)
(*   (ring_product skips values outside the carrier).                        *)
(*   ABC_COST_MARKED_TENSOR_MAP is stated for ring homomorphisms (k,k') f,   *)
(*   as an equality at every z of the format.                                *)
(* - ABC_COST_MARKED_TENSOR_EQ_MUL_PROD_ERASE: the positions other than kk   *)
(*   are {i | i < m} DELETE kk.                                              *)
(* - ABC_COST_FOCUS_PLAY_SUCC_ABOVE_LEMMA, _PRODUCT_SKIP_LEMMA (at the end): *)
(*   the positions other than j < n + 1 are counted by                       *)
(*   \i. if i < j then i else i + 1 on {i | i < n}.                          *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_cost_wave = new_definition
 `abc_cost_wave (L:(S)layout) (M:S) (m:num) =
    tr_tensor_layout_prod (tr_tensor_layout_atom M (ixnums m))
                          (tr_tensor_layout_pow L m)`;;

let abc_cost_marked_tensor = new_definition
 `abc_cost_marked_tensor (k:A ring) (m:num) (U:idx->A) (C:idx->A) =
    \z. ring_product k {j | j < m}
          (\j. (if Ixn j = ixfst z then C else U)
               (ixapp {i | i < m} (ixsnd z) j))`;;

let ABC_COST_WAVE_FMT = prove
 (`!(L:(S)layout) M m.
        tr_tensor_layout_fmt (abc_cost_wave L M m) =
        ixprod (ixnums m) (ixpow (tr_tensor_layout_fmt L) m)`,
  SIMP_TAC[abc_cost_wave; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM;
           TR_TENSOR_LAYOUT_REL_POW; TR_BASIC_FINITE_IXNUMS]);;

let ABC_COST_MARKED_TENSOR_IXAPP_LEMMA = prove
 (`!X m w i. w IN ixpow X m /\ i < m ==> ixapp {i | i < m} w i IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IN_IXPOW);;

let ABC_COST_MARKED_TENSOR_APPLY = prove
 (`!(k:A ring) m U C kk (x:num->idx).
        abc_cost_marked_tensor k m U C
          (ixpair (Ixn kk) (ixfun {i | i < m} x)) =
        ring_product k {j | j < m}
          (\j. if j = kk then C (x j) else U (x j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_cost_marked_tensor; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN;
    FINITE_NUMSEG_LT]);;

let ABC_COST_WAVE_SUPP = prove
 (`!(L:(S)layout) M m s.
        tr_tensor_layout_supp L SUBSET s /\ M IN s
        ==> tr_tensor_layout_supp (abc_cost_wave L M m) SUBSET s`,
  ASM_SMT_TAC[abc_cost_wave; TR_TENSOR_LAYOUT_SUPP_PROD;
    TR_TENSOR_LAYOUT_SUPP_ATOM; TR_BASIC_FINITE_IXNUMS;
    TR_TENSOR_LAYOUT_SUPP_POW]);;

let ABC_COST_MARKED_TENSOR_EQ_MUL_PROD_ERASE = prove
 (`!(k:A ring) m U C (X:idx->bool) kk w.
        kk < m /\ w IN ixpow X m /\
        (!x. x IN X ==> U x IN ring_carrier k /\ C x IN ring_carrier k)
        ==> abc_cost_marked_tensor k m U C (ixpair (Ixn kk) w) =
            ring_mul k (C (ixapp {i | i < m} w kk))
              (ring_product k ({i | i < m} DELETE kk)
                 (\j. U (ixapp {i | i < m} w j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_cost_marked_tensor; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ] THEN
  SUBGOAL_THEN `{i:num | i < m} = kk INSERT ({i | i < m} DELETE kk)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_DELETE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; FINITE_NUMSEG_LT; IN_DELETE;
    ABC_COST_MARKED_TENSOR_IXAPP_LEMMA] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  SIMP_TAC[IN_DELETE]);;

let ABC_COST_MARKED_TENSOR_MAP = prove
 (`!(k:A ring) (k':B ring) f m U C (X:idx->bool) z.
        ring_homomorphism (k,k') f /\
        (!x. x IN X ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        z IN ixprod (ixnums m) (ixpow X m)
        ==> f (abc_cost_marked_tensor k m U C z) =
            abc_cost_marked_tensor k' m (\x. f (U x)) (\x. f (C x)) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `w:idx`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[abc_cost_marked_tensor; TR_BASIC_IXPAIR] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT
       (ASSUME `ring_homomorphism ((k:A ring),(k':B ring)) (f:A->B)`)) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]]);;

let ABC_COST_MARKED_TENSOR_SUB = prove
 (`!(k:A ring) m U C C' (X:idx->bool) z.
        (!x. x IN X
             ==> U x IN ring_carrier k /\ C x IN ring_carrier k /\
                 C' x IN ring_carrier k) /\
        z IN ixprod (ixnums m) (ixpow X m)
        ==> abc_cost_marked_tensor k m U (\x. ring_sub k (C x) (C' x)) z =
            ring_sub k (abc_cost_marked_tensor k m U C z)
                       (abc_cost_marked_tensor k m U C' z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `U:idx->A`;
                 `\x. ring_sub k ((C:idx->A) x) ((C':idx->A) x)`;
                 `X:idx->bool`; `i:num`; `y:idx`]
    ABC_COST_MARKED_TENSOR_EQ_MUL_PROD_ERASE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `U:idx->A`; `C:idx->A`;
                 `X:idx->bool`; `i:num`; `y:idx`]
    ABC_COST_MARKED_TENSOR_EQ_MUL_PROD_ERASE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `U:idx->A`; `C':idx->A`;
                 `X:idx->bool`; `i:num`; `y:idx`]
    ABC_COST_MARKED_TENSOR_EQ_MUL_PROD_ERASE) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_RDISTRIB; RING_PRODUCT;
    ABC_COST_MARKED_TENSOR_IXAPP_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* The positions other than j, counted through: the ring product over them.  *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_FOCUS_PLAY_SUCC_ABOVE_LEMMA = prove
 (`!n j. j < n + 1
         ==> IMAGE (\i. if i < j then i else i + 1) {i | i < n} =
             {i | i < n + 1 /\ ~(i = j)} /\
             (!x y. x < n /\ y < n /\
                    (if x < j then x else x + 1) = (if y < j then y else y + 1)
                    ==> x = y)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `m:num` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_CASES_TAC `(m:num) < j` THENL
       [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        EXISTS_TAC `m - 1` THEN
        SUBGOAL_THEN `~((m:num) - 1 < j)` (fun th -> REWRITE_TAC[th]) THEN
        ASM_ARITH_TAC]];
    REPEAT(POP_ASSUM MP_TAC) THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let ABC_COST_FOCUS_PLAY_PRODUCT_SKIP_LEMMA = prove
 (`!(k:A ring) n j f.
        j < n + 1
        ==> ring_product k {i | i < n + 1 /\ ~(i = j)} f =
            ring_product k {i | i < n} (\i. f (if i < j then i else i + 1))`,
  ASM_SMT_TAC[ABC_COST_FOCUS_PLAY_SUCC_ABOVE_LEMMA; RING_PRODUCT_IMAGE;
    o_DEF]);;

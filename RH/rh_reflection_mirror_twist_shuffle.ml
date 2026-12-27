(* ========================================================================= *)
(* Powers with lanes shuffled. The payload of a twist is a tensor power      *)
(* whose lanes are permuted independently at each site; the same             *)
(* restriction applies before and after shuffling                            *)
(* (RH_REFLECTION_MIRROR_TWIST_SHUFFLE_RES), since the restriction kernel    *)
(* of a power respects all lane permutations.                                *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_twist_tag.ml).                          *)
(*  - Layouts L:(S)layout with formats tr_tensor_layout_fmt L (sets of idx). *)
(*    The lanes are a FINITE set Ns:N->bool of any type; the repeated        *)
(*    layout is rh_reflection_mirror_twist_repeated L Ns =                   *)
(*    tr_tensor_layout_pi Ns (\n. L), whose elements are codes ixfun Ns g,   *)
(*    read by ixapp Ns.                                                      *)
(*  - A site-dependent lane permutation is a function pm:S->N->N with        *)
(*    pm s permutes Ns for all s (pm, since pi is a HOL constant); the       *)
(*    product of sg and pm (at s the composite of sg s and pm s) is          *)
(*    \s. sg s o pm s, the inverse of pm is \s. inverse (pm s), the          *)
(*    identity is \s n. n.                                                   *)
(*  - The pull of a code x along pm is                                       *)
(*    rh_reflection_mirror_twist_pull_lanes L Ns pm x, the code whose lane n *)
(*    is the element of the format related at every site s to lane pm s n    *)
(*    of x (chosen with @; unique by separation).                            *)
(*    RH_REFLECTION_MIRROR_TWIST_PULL_EQUIV: the pull is a bijection of the  *)
(*    format of the repeated layout, with inverse the pull along the         *)
(*    inverse permutations. The code x reindexed along a and the first       *)
(*    components of a code z of pairs are ixfun Ns' (\j. ixapp Ns x (a j))   *)
(*    and ixfun Ns (\n. ixfst (ixapp Ns z n)).                               *)
(*  - Coefficients are a ring k:A ring with field k. The shuffled power is   *)
(*    rh_reflection_mirror_twist_shuffle k L Ns t pm, the tensor             *)
(*    \x. ring_product k Ns (lanes of the pulled code). That t is not zero   *)
(*    is a format point with a nonzero value.                                *)
(*  - Tagged objects, restriction of objects, products of tensors, maps      *)
(*    and products of layouts are rh_reflection_mirror_twist_tag_obj,        *)
(*    tr_schanuel_tensor_price_obj_res, tr_tensor_tmul, tr_tensor_tpi,       *)
(*    tr_tensor_layout_map, tr_tensor_layout_prod; the tags are a FINITE     *)
(*    set Is of idx and the copies a FINITE nonempty set Bs:B->bool, with    *)
(*    b:B->T.                                                                *)
(*  - Equalities of tensors are stated on the format of the repeated         *)
(*    layout; the theorems assume FINITE Ns, that the lane maps are          *)
(*    permutations of Ns, and tensor values in the carrier.                  *)
(*    RH_REFLECTION_MIRROR_TWIST_PULL_REL and the other pull lemmas          *)
(*    (RH_REFLECTION_MIRROR_TWIST_PULL_CONST, _PULL_ONE, _PULL_PULL,         *)
(*    _PULL_MAP, _PULL_PROD) take codes in the format.                       *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/permutations.ml";;
needs "RH/rh_reflection_mirror_twist_tag.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Repeated layouts and pulled lanes.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_repeated = new_definition
 `rh_reflection_mirror_twist_repeated (L:(S)layout) (Ns:N->bool) =
    tr_tensor_layout_pi Ns (\n:N. L)`;;

let rh_reflection_mirror_twist_pull_lanes = new_definition
 `rh_reflection_mirror_twist_pull_lanes (L:(S)layout) (Ns:N->bool)
                                        (pm:S->N->N) (x:idx) =
    ixfun Ns (\n. @y. y IN tr_tensor_layout_fmt L /\
                      !s. tr_tensor_layout_rel L s y (ixapp Ns x (pm s n)))`;;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool).
        FINITE Ns
        ==> tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) =
            ixpi Ns (\n. tr_tensor_layout_fmt L) /\
            !s x y. tr_tensor_layout_rel
                      (rh_reflection_mirror_twist_repeated L Ns) s x y <=>
                    x IN ixpi Ns (\n. tr_tensor_layout_fmt L) /\
                    y IN ixpi Ns (\n. tr_tensor_layout_fmt L) /\
                    !n. n IN Ns
                        ==> tr_tensor_layout_rel L s (ixapp Ns x n)
                                                     (ixapp Ns y n)`,
  SIMP_TAC[rh_reflection_mirror_twist_repeated; TR_TENSOR_LAYOUT_REL_PI]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) pm x n.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        n IN Ns
        ==> ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x) n IN
            tr_tensor_layout_fmt L /\
            !s. tr_tensor_layout_rel L s
                  (ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x) n)
                  (ixapp Ns x (pm s n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_pull_lanes; TR_BASIC_IXAPP_IXFUN] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_GLUE THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA; PERMUTES_IN_IMAGE]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_UNIQUE_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) pm x h.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        (!n. n IN Ns
             ==> h n IN tr_tensor_layout_fmt L /\
                 !s. tr_tensor_layout_rel L s (h n) (ixapp Ns x (pm s n)))
        ==> rh_reflection_mirror_twist_pull_lanes L Ns pm x = ixfun Ns h`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_reflection_mirror_twist_pull_lanes;
    TR_BASIC_IXFUN_EQ] THEN X_GEN_TAC `n:N` THEN DISCH_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_SEPARATE THEN EXISTS_TAC `L:(S)layout` THEN
  ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_IN = prove
 (`!(L:(S)layout) (Ns:N->bool) pm x.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_pull_lanes L Ns pm x IN
            tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA;
    rh_reflection_mirror_twist_pull_lanes; TR_BASIC_IXFUN_IN_IXPI;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_REL = prove
 (`!(L:(S)layout) (Ns:N->bool) pm x s n.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        n IN Ns
        ==> tr_tensor_layout_rel L s
              (ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x) n)
              (ixapp Ns x (pm s n))`,
  SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REL_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) s x y.
        FINITE Ns
        ==> (tr_tensor_layout_rel (rh_reflection_mirror_twist_repeated L Ns)
               s x y <=>
             x IN tr_tensor_layout_fmt
                    (rh_reflection_mirror_twist_repeated L Ns) /\
             y IN tr_tensor_layout_fmt
                    (rh_reflection_mirror_twist_repeated L Ns) /\
             !n. n IN Ns
                 ==> tr_tensor_layout_rel L s (ixapp Ns x n) (ixapp Ns y n))`,
  SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) x m.
        FINITE Ns /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        m IN Ns
        ==> ixapp Ns x m IN tr_tensor_layout_fmt L`,
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) h.
        FINITE Ns
        ==> (ixfun Ns h IN
             tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) <=>
             !n. n IN Ns ==> h n IN tr_tensor_layout_fmt L)`,
  SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA;
           TR_BASIC_IXFUN_IN_IXPI]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_ETA_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) x.
        FINITE Ns /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> ixfun Ns (\n. ixapp Ns x n) = x`,
  ASM_SMT_TAC[ETA_AX; TR_BASIC_IXFUN_IXAPP;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_CONST = prove
 (`!(L:(S)layout) (Ns:N->bool) sg x.
        FINITE Ns /\ sg permutes Ns /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_pull_lanes L Ns (\s:S. sg) x =
            ixfun Ns (\n. ixapp Ns x (sg n))`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_UNIQUE_LEMMA; PERMUTES_IN_IMAGE;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA; TR_TENSOR_LAYOUT_REFL]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_ONE = prove
 (`!(L:(S)layout) (Ns:N->bool) x.
        FINITE Ns /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_pull_lanes L Ns (\s:S n:N. n) x = x`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_PULL_CONST; PERMUTES_ID;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_ETA_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_PULL = prove
 (`!(L:(S)layout) (Ns:N->bool) pm sg x.
        FINITE Ns /\ (!s. pm s permutes Ns) /\ (!s. sg s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_pull_lanes L Ns pm
              (rh_reflection_mirror_twist_pull_lanes L Ns sg x) =
            rh_reflection_mirror_twist_pull_lanes L Ns (\s. sg s o pm s) x`,
  ASM_SMT_TAC[PERMUTES_COMPOSE; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_ETA_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_PULL_IN;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_UNIQUE_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA; o_THM; PERMUTES_IN_IMAGE;
    TR_TENSOR_LAYOUT_TRANS]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_INV_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) pm x.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_pull_lanes L Ns (\s. inverse (pm s))
              (rh_reflection_mirror_twist_pull_lanes L Ns pm x) = x /\
            rh_reflection_mirror_twist_pull_lanes L Ns pm
              (rh_reflection_mirror_twist_pull_lanes L Ns
                 (\s. inverse (pm s)) x) = x`,
  ASM_SIMP_TAC[PERMUTES_INVERSE; RH_REFLECTION_MIRROR_TWIST_PULL_PULL;
    PERMUTES_INVERSES_o; I_DEF; RH_REFLECTION_MIRROR_TWIST_PULL_ONE]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_EQUIV = prove
 (`!(L:(S)layout) (Ns:N->bool) pm.
        FINITE Ns /\ (!s. pm s permutes Ns)
        ==> BIJ (rh_reflection_mirror_twist_pull_lanes L Ns pm)
                (tr_tensor_layout_fmt
                   (rh_reflection_mirror_twist_repeated L Ns))
                (tr_tensor_layout_fmt
                   (rh_reflection_mirror_twist_repeated L Ns)) /\
            (!x. x IN
                 tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
                 ==> rh_reflection_mirror_twist_pull_lanes L Ns
                       (\s. inverse (pm s))
                       (rh_reflection_mirror_twist_pull_lanes L Ns pm x) = x /\
                     rh_reflection_mirror_twist_pull_lanes L Ns pm
                       (rh_reflection_mirror_twist_pull_lanes L Ns
                          (\s. inverse (pm s)) x) = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_INV_LEMMA] THEN
  ASM_SMT_TAC[PERMUTES_INVERSE; BIJ; INJ; SURJ; RH_REFLECTION_MIRROR_TWIST_PULL_IN;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_INV_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_RELATED = prove
 (`!(L:(S)layout) (Ns:N->bool) pm sg x y s.
        FINITE Ns /\ (!s. pm s permutes Ns) /\ (!s. sg s permutes Ns) /\
        pm s = sg s /\
        tr_tensor_layout_rel (rh_reflection_mirror_twist_repeated L Ns) s x y
        ==> tr_tensor_layout_rel (rh_reflection_mirror_twist_repeated L Ns) s
              (rh_reflection_mirror_twist_pull_lanes L Ns pm x)
              (rh_reflection_mirror_twist_pull_lanes L Ns sg y)`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REL_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_PULL_IN; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA;
    PERMUTES_IN_IMAGE; TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_LOCAL = prove
 (`!(L:(S)layout) (Ns:N->bool) pm.
        FINITE Ns /\ (!s. pm s permutes Ns)
        ==> tr_tensor_layout_local (rh_reflection_mirror_twist_repeated L Ns)
              (rh_reflection_mirror_twist_repeated L Ns)
              (rh_reflection_mirror_twist_pull_lanes L Ns pm)`,
  ASM_SMT_TAC[tr_tensor_layout_local; RH_REFLECTION_MIRROR_TWIST_PULL_RELATED]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_MAP = prove
 (`!(L:(S)layout) (f:S->T) (Ns:N->bool) pm x.
        FINITE Ns /\ (!w. pm w permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_pull_lanes (tr_tensor_layout_map L f)
              Ns pm x =
            rh_reflection_mirror_twist_pull_lanes L Ns (\s. pm (f s)) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x IN tr_tensor_layout_fmt
           (rh_reflection_mirror_twist_repeated
              (tr_tensor_layout_map (L:(S)layout) (f:S->T)) (Ns:N->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated
                                   (L:(S)layout) (Ns:N->bool))` THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA;
                 TR_TENSOR_LAYOUT_REL_MAP];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_ETA_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_PULL_IN;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_UNIQUE_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA; TR_TENSOR_LAYOUT_REL_MAP]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_PROD = prove
 (`!(L:(S)layout) (M:(S)layout) (Ns:N->bool) pm z.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        z IN tr_tensor_layout_fmt
               (rh_reflection_mirror_twist_repeated (tr_tensor_layout_prod L M)
                                                    Ns)
        ==> rh_reflection_mirror_twist_pull_lanes (tr_tensor_layout_prod L M)
              Ns pm z =
            ixfun Ns
              (\n. ixpair
                     (ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm
                                  (ixfun Ns (\m. ixfst (ixapp Ns z m)))) n)
                     (ixapp Ns (rh_reflection_mirror_twist_pull_lanes M Ns pm
                                  (ixfun Ns (\m. ixsnd (ixapp Ns z m)))) n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:N. m IN (Ns:N->bool)
          ==> ixapp Ns z m IN
              ixprod (tr_tensor_layout_fmt (L:(S)layout))
                     (tr_tensor_layout_fmt (M:(S)layout))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA;
     TR_TENSOR_LAYOUT_REL_PROD];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA; TR_BASIC_IXPROD_FST_SND;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_UNIQUE_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA; PERMUTES_IN_IMAGE;
    TR_BASIC_IXAPP_IXFUN; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXPAIR]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_SHARED = prove
 (`!(J:C->bool) (f:C->S) (X:idx->bool) (Ns:N->bool) pm x n i.
        FINITE J /\ FINITE X /\ FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt
               (rh_reflection_mirror_twist_repeated
                  (tr_tensor_layout_shared J f X) Ns) /\
        n IN Ns /\ i IN J
        ==> ixapp J (ixapp Ns (rh_reflection_mirror_twist_pull_lanes
                                 (tr_tensor_layout_shared J f X) Ns pm x) n) i =
            ixapp J (ixapp Ns x (pm (f i) n)) i`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA; tr_tensor_layout_shared;
    TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_ATOM]);;

let RH_REFLECTION_MIRROR_TWIST_PULL_INTERTWINE = prove
 (`!(L:(S)layout) (Ns:N->bool) (Ns':M->bool) (a:M->N) pm sg x i.
        FINITE Ns /\ FINITE Ns' /\ (!j. j IN Ns' ==> a j IN Ns) /\
        (!s. pm s permutes Ns) /\ (!s. sg s permutes Ns') /\
        (!s j. j IN Ns' ==> pm s (a j) = a (sg s j)) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        i IN Ns'
        ==> ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x) (a i) =
            ixapp Ns' (rh_reflection_mirror_twist_pull_lanes L Ns' sg
                         (ixfun Ns' (\j. ixapp Ns x (a j)))) i`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA; TR_TENSOR_LAYOUT_SEPARATE;
    PERMUTES_IN_IMAGE; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_LAYOUT_SYMM;
    TR_TENSOR_LAYOUT_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Shuffled powers.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_shuffle = new_definition
 `rh_reflection_mirror_twist_shuffle (k:A ring) (L:(S)layout) (Ns:N->bool)
                                     (t:idx->A) (pm:S->N->N) =
    \x. ring_product k Ns
          (\n. t (ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x)
                        n))`;;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PERM_LEMMA = prove
 (`!(k:A ring) (p:N->N) (s:N->bool) (g:N->A).
        p permutes s ==> ring_product k s (\n. g (p n)) = ring_product k s g`,
  ASM_SMT_TAC[RING_PRODUCT_IMAGE; PERMUTES_IMAGE; PERMUTES_INJECTIVE; o_DEF]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_NE = prove
 (`!(k:A ring) (L:(S)layout) (Ns:N->bool) t pm.
        field k /\ FINITE Ns /\ (!s. pm s permutes Ns) /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (?v. v IN tr_tensor_layout_fmt L /\ ~(t v = ring_0 k))
        ==> ?x. x IN tr_tensor_layout_fmt
                       (rh_reflection_mirror_twist_repeated L Ns) /\
                ~(rh_reflection_mirror_twist_shuffle k L Ns t pm x =
                  ring_0 k)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `rh_reflection_mirror_twist_pull_lanes (L:(S)layout)
                (Ns:N->bool) (\s. inverse ((pm:S->N->N) s))
                (ixfun Ns (\n:N. v))` THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_PULL_IN;
               RH_REFLECTION_MIRROR_TWIST_SHUFFLE_INV_LEMMA;
               rh_reflection_mirror_twist_shuffle; FIELD_PRODUCT_EQ_0;
                 RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA; PERMUTES_INVERSE] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PURE = prove
 (`!(k:A ring) (L:(S)layout) (Ns:N->bool) t pm x.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        tr_tensor_layout_pure k L t /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> ring_product k Ns
              (\n. t (ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x)
                            n)) =
            ring_product k Ns (\n. t (ixapp Ns x n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ss:S->bool`; `c:A`; `f:S->idx->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:N->idx.
        (!n. n IN Ns ==> h n IN tr_tensor_layout_fmt (L:(S)layout))
        ==> ring_product k Ns (\n. (t:idx->A) (h n)) =
            ring_mul k (ring_product k (Ns:N->bool) (\n. c))
              (ring_product k (ss:S->bool)
                 (\i. ring_product k Ns (\n. (f:S->idx->A) i (h n))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_product k (Ns:N->bool)
        (\n. ring_mul k (c:A) (ring_product k ss
                                 (\i. (f:S->idx->A) i ((h:N->idx) n))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_MUL; RING_PRODUCT] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\n:N i:S. (f:S->idx->A) i ((h:N->idx) n)`;
                   `Ns:N->bool`; `ss:S->bool`] RING_PRODUCT_SWAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA;
               RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `i:S` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k (Ns:N->bool)
      (\n. (f:S->idx->A) i (ixapp Ns x ((pm:S->N->N) i n)))` THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; tr_tensor_layout_at;
    RH_REFLECTION_MIRROR_TWIST_PULL_REL;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PERM_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_EQ_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) x h.
        FINITE Ns /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        (!n. n IN Ns ==> h n = ixapp Ns x n)
        ==> ixfun Ns h = x`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_ETA_LEMMA; TR_BASIC_IXFUN_EQ]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_KERNEL_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) (Ns:N->bool) pm f x y.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        y IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated M Ns)
        ==> ring_product k Ns
              (\n. f (ixpair
                        (ixapp Ns (rh_reflection_mirror_twist_pull_lanes
                                     L Ns pm x) n)
                        (ixapp Ns (rh_reflection_mirror_twist_pull_lanes
                                     M Ns pm y) n))) =
            ring_product k Ns (\n. f (ixpair (ixapp Ns x n) (ixapp Ns y n)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = ixfun Ns (\n:N. ixpair (ixapp Ns x n) (ixapp Ns y n))` THEN
  SUBGOAL_THEN
   `(!n:N. n IN Ns ==> ixapp Ns z n = ixpair (ixapp Ns x n) (ixapp Ns y n)) /\
    z IN tr_tensor_layout_fmt
      (rh_reflection_mirror_twist_repeated
         (tr_tensor_layout_prod (L:(S)layout) (M:(S)layout)) (Ns:N->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA;
     TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
     RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ixfun Ns (\m:N. ixfst (ixapp Ns z m)) = x /\
    ixfun Ns (\m:N. ixsnd (ixapp Ns z m)) = y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_EQ_LEMMA; TR_BASIC_IXPAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_prod (L:(S)layout) (M:(S)layout)`;
                 `Ns:N->bool`; `f:idx->A`; `pm:S->N->N`; `z:idx`]
         RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PURE) THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_PULL_PROD] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_IN_LEMMA = prove
 (`!(L:(S)layout) (Ns:N->bool) pm x n.
        FINITE Ns /\ (!s. pm s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
        n IN Ns
        ==> ixapp Ns (rh_reflection_mirror_twist_pull_lanes L Ns pm x) n IN
            tr_tensor_layout_fmt L`,
  SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_RES = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) t u (Ns:N->bool) (Bs:B->bool)
    (Is:idx->bool) (pm:idx->S->N->N) (g:S->T) (b:B->T).
        field k /\ FINITE Ns /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i s. i IN Is ==> pm i s permutes Ns) /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> u y IN ring_carrier k) /\
        tr_tensor_layout_res k L t M u
        ==> tr_schanuel_tensor_price_obj_res k
              (rh_reflection_mirror_twist_tag_obj k Bs b Is
                 (tr_tensor_layout_map
                    (rh_reflection_mirror_twist_repeated L Ns) g)
                 (\i. rh_reflection_mirror_twist_shuffle k L Ns t (pm i)))
              (rh_reflection_mirror_twist_tag_obj k Bs b Is
                 (tr_tensor_layout_map
                    (rh_reflection_mirror_twist_repeated M Ns) g)
                 (\i. rh_reflection_mirror_twist_shuffle k M Ns u (pm i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `tr_tensor_layout_res (k:A ring) (L:(S)layout) t (M:(S)layout) u` THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_RES THEN
  EXISTS_TAC
   `\z. ring_product k (Ns:N->bool)
          (\n. (f:idx->A) (ixpair (ixapp Ns (ixfst z) n)
                                  (ixapp Ns (ixsnd z) n)))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_twist_shuffle; RING_PRODUCT];
    REWRITE_TAC[rh_reflection_mirror_twist_shuffle; RING_PRODUCT];
    REWRITE_TAC[GSYM TR_TENSOR_LAYOUT_MAP_PROD] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MAP THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:N` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
    EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) (M:(S)layout)` THEN
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_PROD_PAIR; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REL_LEMMA];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_shuffle; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN `!s:S. inverse((pm:idx->S->N->N) i s) permutes Ns`
  ASSUME_TAC THENL [ASM_SMT_TAC[PERMUTES_INVERSE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt
                  (rh_reflection_mirror_twist_repeated (L:(S)layout)
                                                       (Ns:N->bool)))
      (\X. ring_product k Ns
             (\n. ring_mul k ((t:idx->A) (ixapp Ns X n))
                    ((f:idx->A) (ixpair (ixapp Ns X n)
                       (ixapp Ns (rh_reflection_mirror_twist_pull_lanes
                                    (M:(S)layout) Ns ((pm:idx->S->N->N) i) y)
                              n)))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_product k (Ns:N->bool)
        (\n. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
               (\x. ring_mul k ((t:idx->A) x)
                      ((f:idx->A) (ixpair x
                         (ixapp Ns (rh_reflection_mirror_twist_pull_lanes
                                      (M:(S)layout) Ns ((pm:idx->S->N->N) i) y)
                                n)))))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_IN_LEMMA];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `Ns:N->bool`; `\n:N. tr_tensor_layout_fmt (L:(S)layout)`;
      `\n:N x. ring_mul k ((t:idx->A) x)
                 ((f:idx->A) (ixpair x
                    (ixapp Ns (rh_reflection_mirror_twist_pull_lanes
                                 (M:(S)layout) Ns ((pm:idx->S->N->N) i) y)
                           n)))`]
     TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; TR_TENSOR_LAYOUT_PURE_IN_CARRIER;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
      RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_IN_LEMMA];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`rh_reflection_mirror_twist_pull_lanes (L:(S)layout) (Ns:N->bool)
       ((pm:idx->S->N->N) i)`;
    `rh_reflection_mirror_twist_pull_lanes (L:(S)layout) (Ns:N->bool)
       (\s. inverse ((pm:idx->S->N->N) i s))`] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_PULL_IN;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_INV_LEMMA;
      RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\n:N. (t:idx->A) (ixapp Ns
       (rh_reflection_mirror_twist_pull_lanes (L:(S)layout) Ns
          ((pm:idx->S->N->N) i) x) n)`;
    `\n:N. (f:idx->A) (ixpair (ixapp Ns
       (rh_reflection_mirror_twist_pull_lanes (L:(S)layout) Ns
          ((pm:idx->S->N->N) i) x) n)
       (ixapp Ns (rh_reflection_mirror_twist_pull_lanes (M:(S)layout) Ns
          ((pm:idx->S->N->N) i) y) n))`;
    `Ns:N->bool`] RING_PRODUCT_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_IN_LEMMA;
      TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_KERNEL_LEMMA;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REPEATED_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_SHIFT = prove
 (`!(k:A ring) (L:(S)layout) (Ns:N->bool) t pm sg x.
        FINITE Ns /\ (!s. pm s permutes Ns) /\ (!s. sg s permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_shuffle k L Ns t (\s. sg s o pm s) x =
            rh_reflection_mirror_twist_shuffle k L Ns t pm
              (rh_reflection_mirror_twist_pull_lanes L Ns sg x)`,
  ASM_SIMP_TAC[rh_reflection_mirror_twist_shuffle;
    RH_REFLECTION_MIRROR_TWIST_PULL_PULL]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_CONST = prove
 (`!(k:A ring) (L:(S)layout) (Ns:N->bool) t sg x.
        FINITE Ns /\ sg permutes Ns /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_shuffle k L Ns t (\s:S. sg) x =
            tr_tensor_tpi k Ns (\n:N. t) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_shuffle; tr_tensor_tpi;
               RH_REFLECTION_MIRROR_TWIST_PULL_CONST] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k (Ns:N->bool) (\n. (t:idx->A) (ixapp Ns x ((sg:N->N) n)))` THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PERM_LEMMA]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_MAP = prove
 (`!(k:A ring) (L:(S)layout) (f:S->T) (Ns:N->bool) t pm x.
        FINITE Ns /\ (!w. pm w permutes Ns) /\
        x IN tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns)
        ==> rh_reflection_mirror_twist_shuffle k (tr_tensor_layout_map L f)
              Ns t pm x =
            rh_reflection_mirror_twist_shuffle k L Ns t (\s. pm (f s)) x`,
  ASM_SIMP_TAC[rh_reflection_mirror_twist_shuffle;
    RH_REFLECTION_MIRROR_TWIST_PULL_MAP]);;

let RH_REFLECTION_MIRROR_TWIST_SHUFFLE_PROD = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) t u (Ns:N->bool) (Bs:B->bool)
    (Is:idx->bool) (pm:idx->S->N->N) (g:S->T) (b:B->T).
        field k /\ FINITE Ns /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i s. i IN Is ==> pm i s permutes Ns) /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> u y IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is
              (tr_tensor_layout_map
                 (rh_reflection_mirror_twist_repeated
                    (tr_tensor_layout_prod L M) Ns) g)
              (\i. rh_reflection_mirror_twist_shuffle k
                     (tr_tensor_layout_prod L M) Ns (tr_tensor_tmul k t u)
                     (pm i)) =
            rh_reflection_mirror_twist_tag_obj k Bs b Is
              (tr_tensor_layout_prod
                 (tr_tensor_layout_map
                    (rh_reflection_mirror_twist_repeated L Ns) g)
                 (tr_tensor_layout_map
                    (rh_reflection_mirror_twist_repeated M Ns) g))
              (\i. tr_tensor_tmul k
                     (rh_reflection_mirror_twist_shuffle k L Ns t (pm i))
                     (rh_reflection_mirror_twist_shuffle k M Ns u (pm i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z n. z IN tr_tensor_layout_fmt
                 (rh_reflection_mirror_twist_repeated
                    (tr_tensor_layout_prod (L:(S)layout) (M:(S)layout))
                    (Ns:N->bool)) /\ n IN Ns
          ==> ixapp Ns z n IN
              ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA;
     TR_TENSOR_LAYOUT_REL_PROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN tr_tensor_layout_fmt
               (rh_reflection_mirror_twist_repeated
                  (tr_tensor_layout_prod (L:(S)layout) (M:(S)layout))
                  (Ns:N->bool))
        ==> ixfun Ns (\n. ixfst (ixapp Ns z n)) IN
            tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated L Ns) /\
            ixfun Ns (\n. ixsnd (ixapp Ns z n)) IN
            tr_tensor_layout_fmt (rh_reflection_mirror_twist_repeated M Ns)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA;
     TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR THEN
  EXISTS_TAC
   `\z. ixpair (ixfun (Ns:N->bool) (\n. ixfst (ixapp Ns z n)))
               (ixfun Ns (\n. ixsnd (ixapp Ns z n)))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_reflection_mirror_twist_shuffle; RING_PRODUCT];
    SIMP_TAC[tr_tensor_tmul; rh_reflection_mirror_twist_shuffle; RING_MUL;
      RING_PRODUCT];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_PROD; BIJ; INJ; SURJ;
      TR_BASIC_IXPAIR_IN_IXPROD] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXPAIR; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_ETA_LEMMA;
       TR_BASIC_IXFUN_EQ; TR_BASIC_IXPROD_FST_SND];
      REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN X_GEN_TAC `p:idx` THEN
      DISCH_THEN(X_CHOOSE_THEN `x:idx` (X_CHOOSE_THEN `y:idx`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ixfun (Ns:N->bool) (\n. ixpair (ixapp Ns x n) (ixapp Ns y n))` THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_LEMMA;
                   TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
                   RH_REFLECTION_MIRROR_TWIST_SHUFFLE_APP_LEMMA;
                   TR_BASIC_IXPAIR] THEN
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_SHUFFLE_FUN_EQ_LEMMA;
        TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR]];
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_MAP;
      TR_TENSOR_LAYOUT_REL_PROD_PAIR; RH_REFLECTION_MIRROR_TWIST_SHUFFLE_REL_LEMMA;
      TR_BASIC_IXAPP_IXFUN; TR_TENSOR_LAYOUT_REL_PROD];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_shuffle; tr_tensor_tmul;
              TR_BASIC_IXPAIR] THEN
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_PULL_PROD; RING_PRODUCT_EQ;
    TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR; RING_PRODUCT_MUL;
    RH_REFLECTION_MIRROR_TWIST_SHUFFLE_LANE_IN_LEMMA]);;

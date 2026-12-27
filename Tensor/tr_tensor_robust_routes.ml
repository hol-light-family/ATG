(* ========================================================================= *)
(* Building routes. Zero-one relations are priced (tr_tensor_robust_pays)    *)
(* under conjunction, finite universal quantification, local pullback,       *)
(* site-local relations, equality of two site-local signals (a wire) and     *)
(* unique projection; routes (tr_tensor_robust_can_route) are monotone in    *)
(* the cost, closed under parallel composition and local reindexing, and     *)
(* are built from additive systems of constraints with trivial homogeneous   *)
(* kernel. Parallel repetition of the route of an amplifier gives a route    *)
(* for the powers.                                                           *)
(*                                                                           *)
(*   tr_tensor_robust_pays L P c      the zero-one tensor of the relation P  *)
(*                                    has the price c on L                   *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_robust_amplifier_spec.ml): the  *)
(* plane is real^2 with dist, layouts (real^2)layout; predicates on formats  *)
(* are predicates on idx used on the formats, and all quantifiers over the   *)
(* format of a layout L range over tr_tensor_layout_fmt L.                   *)
(* - The index sets of TR_TENSOR_ROBUST_PAYS_ALL, _PAYS_ALL_ZERO,            *)
(*   TR_TENSOR_ROBUST_CAN_ROUTE_PI and TR_TENSOR_ROBUST_TPI_NE_ZERO are      *)
(*   finite sets J of any type B; the coordinates of a pi point are          *)
(*   ixapp J x i.                                                            *)
(* - TR_TENSOR_ROBUST_PAYS_EQ: the values of the signals lie in a finite     *)
(*   set A:B->bool of any type, with the signals f, g : idx -> B taking      *)
(*   values in A on the format of L.                                         *)
(* - TR_TENSOR_ROBUST_PAYS_PROJECTED: the product is the product layout,     *)
(*   points ixpair x z; the projected relation quantifies z over the format  *)
(*   of M.                                                                   *)
(* - TR_TENSOR_ROBUST_CAN_ROUTE_PULL and _CAN_ROUTE_REINDEX: f is injective  *)
(*   on the format of L'; that x lies in the range of f is the existence of  *)
(*   a preimage in the format of L'; the reindexing e is BIJ e between the   *)
(*   formats.                                                                *)
(* - TR_TENSOR_ROBUST_CAN_ROUTE_ADDITIVE: the group structures on the        *)
(*   formats are groups GX, GZ, GA:idx group with carriers the formats of    *)
(*   L, M, N; differences on the points ((x,z),a) are group_div              *)
(*   componentwise, zero is group_id; the system is a predicate Sy on the    *)
(*   points ixpair (ixpair x z) a of the triple product, its laws are stated *)
(*   on the carriers.                                                        *)
(* - TR_TENSOR_ROBUST_AMPLIFIER_POW_ROUTE uses the amplifier through its     *)
(*   route only; since tr_tensor_robust_amplifier is an existence predicate, *)
(*   the theorem takes the data U, H, place of the amplifier and its route,  *)
(*   for any cost c. The output index set is the CROSS of the numbers below  *)
(*   n with H, and the coordinate k of a point of a power is ixapp at the    *)
(*   numbers below n (as in the pow layouts).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Tensor/tr_tensor_price_basic.ml";;
needs "Tensor/tr_tensor_robust_amplifier_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pricing zero-one relations.                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_robust_pays = new_definition
 `tr_tensor_robust_pays (L:(real^2)layout) (P:idx->bool) (c:real) <=>
    tr_tensor_tp dist L (\x. tr_tensor_robust_ind (P x)) c`;;

let TR_TENSOR_ROBUST_PAYS_MONO = prove
 (`!(L:(real^2)layout) P c c'.
        tr_tensor_robust_pays L P c /\ c <= c'
        ==> tr_tensor_robust_pays L P c'`,
  REWRITE_TAC[tr_tensor_robust_pays] THEN MESON_TAC[TR_TENSOR_TP_MONO]);;

let TR_TENSOR_ROBUST_PAYS_CONGR = prove
 (`!(L:(real^2)layout) P Q c.
        tr_tensor_robust_pays L P c /\
        (!x. x IN tr_tensor_layout_fmt L ==> (P x <=> Q x))
        ==> tr_tensor_robust_pays L Q c`,
  ASM_SMT_TAC[tr_tensor_robust_pays; TR_TENSOR_TP_CONGR]);;

let TR_TENSOR_ROBUST_PAYS_BOTH = prove
 (`!(L:(real^2)layout) P Q c c'.
        tr_tensor_robust_pays L P c /\ tr_tensor_robust_pays L Q c'
        ==> tr_tensor_robust_pays L (\x. P x /\ Q x) (c + c')`,
  ASM_SIMP_TAC[tr_tensor_robust_pays; TR_TENSOR_TP_MUL;
    TR_TENSOR_ROBUST_IND_AND]);;

let TR_TENSOR_ROBUST_PAYS_ALL = prove
 (`!(L:(real^2)layout) (J:B->bool) (P:B->idx->bool) c.
        FINITE J /\ (!i. i IN J ==> tr_tensor_robust_pays L (P i) (c i))
        ==> tr_tensor_robust_pays L (\x. !i. i IN J ==> P i x) (sum J c)`,
  ASM_SIMP_TAC[tr_tensor_robust_pays; TR_TENSOR_TP_PROD; TR_TENSOR_ROBUST_IND_FORALL]);;

let TR_TENSOR_ROBUST_PAYS_BOTH_ZERO = prove
 (`!(L:(real^2)layout) P Q.
        tr_tensor_robust_pays L P (&0) /\ tr_tensor_robust_pays L Q (&0)
        ==> tr_tensor_robust_pays L (\x. P x /\ Q x) (&0)`,
  ASM_SMT_TAC[TR_TENSOR_ROBUST_PAYS_BOTH]);;

let TR_TENSOR_ROBUST_PAYS_ALL_ZERO = prove
 (`!(L:(real^2)layout) (J:B->bool) (P:B->idx->bool).
        FINITE J /\ (!i. i IN J ==> tr_tensor_robust_pays L (P i) (&0))
        ==> tr_tensor_robust_pays L (\x. !i. i IN J ==> P i x) (&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] TR_TENSOR_ROBUST_PAYS_ALL)) THEN
  ASM_REWRITE_TAC[SUM_0]);;

let TR_TENSOR_ROBUST_PAYS_PULL = prove
 (`!(L:(real^2)layout) L' P c f.
        tr_tensor_robust_pays L P c /\ tr_tensor_layout_local L' L f
        ==> tr_tensor_robust_pays L' (\x. P (f x)) c`,
  SMT_TAC[tr_tensor_robust_pays; TR_TENSOR_TP_PULL]);;

let TR_TENSOR_ROBUST_PAYS_SITE = prove
 (`!(L:(real^2)layout) s P.
        tr_tensor_layout_at L s P ==> tr_tensor_robust_pays L P (&0)`,
  ASM_SMT_TAC[tr_tensor_robust_pays; TR_TENSOR_LAYOUT_AT_TP; TR_TENSOR_LAYOUT_AT_THEN_APPLY]);;

let TR_TENSOR_ROBUST_BIJ_INVERSE_LEMMA = prove
 (`!(f:A->B) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  MATCH_ACCEPT_TAC TR_TENSOR_FLAT_PROFILE_BIJ_INVERSE);;

let TR_TENSOR_ROBUST_PAYS_EQ = prove
 (`!(L:(real^2)layout) (A:B->bool) (f:idx->B) g s t.
        FINITE A /\
        (!x. x IN tr_tensor_layout_fmt L ==> f x IN A /\ g x IN A) /\
        tr_tensor_layout_at L s f /\ tr_tensor_layout_at L t g
        ==> tr_tensor_robust_pays L (\x. f x = g x)
              (dist(s,t) * tr_tensor_bits A)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:idx->B` o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':B->idx` STRIP_ASSUME_TAC o
    MATCH_MP TR_TENSOR_ROBUST_BIJ_INVERSE_LEMMA) THEN
  SUBGOAL_THEN `tr_tensor_bits (A:B->bool) = tr_tensor_bits (ixnums (CARD A))`
  SUBST1_TAC THENL [ASM_SMT_TAC[TR_TENSOR_BITS_CONGR]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_robust_pays] THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x. tr_tensor_wire complex_ring
                    (ixpair ((e':B->idx) (f x)) (e' ((g:idx->B) x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`dist:real^2#real^2->real`; `s:real^2`; `t:real^2`;
                   `ixnums (CARD (A:B->bool))`] TR_TENSOR_TP_WIRE) THEN
    REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_PULL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[tr_tensor_layout_wire] THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_AT_LOCAL_ATOM;
      TR_BASIC_FINITE_IXNUMS; TR_TENSOR_LAYOUT_AT_THEN_APPLY];
    ASM_SMT_TAC[TR_TENSOR_WIRE_APPLY; tr_tensor_robust_ind; COMPLEX_RING_CLAUSES]]);;

let TR_TENSOR_ROBUST_PAYS_PROJECTED = prove
 (`!(L:(real^2)layout) M P c.
        tr_tensor_robust_pays (tr_tensor_layout_prod L M) P c /\
        (!x z z'. x IN tr_tensor_layout_fmt L /\
                  z IN tr_tensor_layout_fmt M /\ z' IN tr_tensor_layout_fmt M /\
                  P (ixpair x z) /\ P (ixpair x z')
                  ==> z = z')
        ==> tr_tensor_robust_pays L
              (\x. ?z. z IN tr_tensor_layout_fmt M /\ P (ixpair x z)) c`,
  REWRITE_TAC[tr_tensor_robust_pays] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o MATCH_MP TR_TENSOR_TP_CONTRACT) THEN
  DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
  EXISTS_TAC `\x. vsum (tr_tensor_layout_fmt (M:(real^2)layout))
                    (\y. tr_tensor_robust_ind ((P:idx->bool) (ixpair x y)))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC TR_TENSOR_ROBUST_IND_EXISTS THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Routes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_CAN_ROUTE_MONO = prove
 (`!(L:(real^2)layout) P r M Q c c'.
        tr_tensor_robust_can_route L P r M Q c /\ c <= c'
        ==> tr_tensor_robust_can_route L P r M Q c'`,
  REWRITE_TAC[tr_tensor_robust_can_route; tr_tensor_robust_is_route] THEN
  ASM_SMT_TAC[TR_TENSOR_TP_MONO]);;

let TR_TENSOR_ROBUST_LOCAL_PI_PAIR_LEMMA = prove
 (`!(J:B->bool) (L:B->(real^2)layout) M i.
        FINITE J /\ i IN J
        ==> tr_tensor_layout_local
              (tr_tensor_layout_prod (tr_tensor_layout_pi J L) (tr_tensor_layout_pi J M))
              (tr_tensor_layout_prod (L i) (M i))
              (\p. ixpair (ixapp J (ixfst p) i) (ixapp J (ixsnd p) i))`,
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_PI;
               TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_ROBUST_CAN_ROUTE_PI = prove
 (`!(J:B->bool) (L:B->(real^2)layout) P r M Q c.
        FINITE J /\
        (!i. i IN J
             ==> tr_tensor_robust_can_route (L i) (P i) (r i) (M i) (Q i) (c i))
        ==> tr_tensor_robust_can_route (tr_tensor_layout_pi J L)
              (\x. !i. i IN J ==> P i (ixapp J x i))
              (\x y. !i. i IN J ==> r i (ixapp J x i) (ixapp J y i))
              (tr_tensor_layout_pi J M)
              (\z. !i. i IN J ==> Q i (ixapp J z i))
              (sum J c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_robust_can_route] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `OK:B->idx->bool` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `\p:idx. !i. i IN J ==> (OK:B->idx->bool) i
                (ixpair (ixapp J (ixfst p) i) (ixapp J (ixsnd p) i))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_robust_is_route]) THEN
  SIMP_TAC[tr_tensor_robust_is_route; TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_REL_PI;
    ASSUME `FINITE (J:B->bool)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_ROBUST_PAYS_ALL)) THEN
       ASM_REWRITE_TAC[tr_tensor_robust_pays] THEN
       DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
       MP_TAC(ISPECL [`tr_tensor_layout_prod ((L:B->(real^2)layout) i) ((M:B->(real^2)layout) i)`;
                      `tr_tensor_layout_prod (tr_tensor_layout_pi J (L:B->(real^2)layout))
                                             (tr_tensor_layout_pi J (M:B->(real^2)layout))`;
                      `(OK:B->idx->bool) i`; `(c:B->real) i`;
                      `\p:idx. ixpair (ixapp (J:B->bool) (ixfst p) i) (ixapp J (ixsnd p) i)`]
         TR_TENSOR_ROBUST_PAYS_PULL) THEN
       ASM_SMT_TAC[tr_tensor_robust_pays; TR_TENSOR_ROBUST_LOCAL_PI_PAIR_LEMMA];
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
       EQ_TAC THENL
        [DISCH_TAC THEN
         SUBGOAL_THEN
          `!i. ?x:idx. i IN J
                       ==> x IN tr_tensor_layout_fmt ((L:B->(real^2)layout) i) /\
                           (P:B->idx->bool) i x /\
                           (OK:B->idx->bool) i (ixpair x (ixapp J z i))`
         MP_TAC THENL
          [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
           ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN]];
         ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]];
    ASM_SMT_TAC[TR_BASIC_IXPI_EXT; TR_BASIC_IXAPP_IN_IXPI]]);;

let TR_TENSOR_ROBUST_CAN_ROUTE_PULL = prove
 (`!(L:(real^2)layout) P r M Q c (L':(real^2)layout) P' r'
    (M':(real^2)layout) Q' f g.
        tr_tensor_robust_can_route L P r M Q c /\
        (!x y. x IN tr_tensor_layout_fmt L' /\ y IN tr_tensor_layout_fmt L' /\
               f x = f y ==> x = y) /\
        tr_tensor_layout_local L' L f /\ tr_tensor_layout_local M' M g /\
        (!x. x IN tr_tensor_layout_fmt L' ==> (P' x <=> P (f x))) /\
        (!x. x IN tr_tensor_layout_fmt L /\ P x
             ==> ?x'. x' IN tr_tensor_layout_fmt L' /\ f x' = x) /\
        (!x y. x IN tr_tensor_layout_fmt L' /\ y IN tr_tensor_layout_fmt L' /\
               r' x y ==> r (f x) (f y)) /\
        (!z. z IN tr_tensor_layout_fmt M' ==> (Q' z <=> Q (g z)))
        ==> tr_tensor_robust_can_route L' P' r' M' Q' c`,
  REWRITE_TAC[tr_tensor_robust_can_route; tr_tensor_robust_is_route] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `ok:idx->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\p:idx. (ok:idx->bool) (ixpair ((f:idx->idx) (ixfst p))
                                            ((g:idx->idx) (ixsnd p)))` THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_TENSOR_TP_PULL)) THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
       MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN CONJ_TAC THEN
       MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THENL
        [EXISTS_TAC `L':(real^2)layout`; EXISTS_TAC `M':(real^2)layout`] THEN
       ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN]]);;

let TR_TENSOR_ROBUST_CAN_ROUTE_REINDEX = prove
 (`!(L:(real^2)layout) P r M Q c (L':(real^2)layout) P' r'
    (M':(real^2)layout) Q' e g.
        tr_tensor_robust_can_route L P r M Q c /\
        BIJ e (tr_tensor_layout_fmt L') (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local L' L e /\ tr_tensor_layout_local M' M g /\
        (!x. x IN tr_tensor_layout_fmt L' ==> (P' x <=> P (e x))) /\
        (!x y. x IN tr_tensor_layout_fmt L' /\ y IN tr_tensor_layout_fmt L' /\
               r' x y ==> r (e x) (e y)) /\
        (!z. z IN tr_tensor_layout_fmt M' ==> (Q' z <=> Q (g z)))
        ==> tr_tensor_robust_can_route L' P' r' M' Q' c`,
  ASM_SMT_TAC[TR_TENSOR_ROBUST_CAN_ROUTE_PULL; BIJ; INJ; SURJ]);;

let TR_TENSOR_ROBUST_CAN_ROUTE_ADDITIVE = prove
 (`!(L:(real^2)layout) P r (M:(real^2)layout) Q c (N:(real^2)layout)
    (Sy:idx->bool) (GX:idx group) (GZ:idx group) (GA:idx group).
        group_carrier GX = tr_tensor_layout_fmt L /\
        group_carrier GZ = tr_tensor_layout_fmt M /\
        group_carrier GA = tr_tensor_layout_fmt N /\
        tr_tensor_robust_pays
          (tr_tensor_layout_prod (tr_tensor_layout_prod L M) N) Sy c /\
        (!x z a y w b.
            x IN group_carrier GX /\ z IN group_carrier GZ /\
            a IN group_carrier GA /\ y IN group_carrier GX /\
            w IN group_carrier GZ /\ b IN group_carrier GA /\
            Sy (ixpair (ixpair x z) a) /\ Sy (ixpair (ixpair y w) b)
            ==> Sy (ixpair (ixpair (group_div GX x y) (group_div GZ z w))
                           (group_div GA a b))) /\
        (!x z a. x IN group_carrier GX /\ z IN group_carrier GZ /\
                 a IN group_carrier GA /\ P x /\ Sy (ixpair (ixpair x z) a)
                 ==> Q z) /\
        (!z. z IN group_carrier GZ /\ Q z
             ==> ?x a. x IN group_carrier GX /\ a IN group_carrier GA /\
                       P x /\ Sy (ixpair (ixpair x z) a)) /\
        (!x a. x IN group_carrier GX /\ a IN group_carrier GA /\ P x /\
               Sy (ixpair (ixpair x (group_id GZ)) a)
               ==> x = group_id GX /\ a = group_id GA) /\
        P (group_id GX) /\
        (!x y. x IN group_carrier GX /\ y IN group_carrier GX /\ r x y
               ==> P (group_div GX x y))
        ==> tr_tensor_robust_can_route L P r M Q c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["cx";"cz";"ca";"tp";"sub";"sound";"complete";"ker";"p0";"hr"]
    (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!z x y a b. z IN tr_tensor_layout_fmt (M:(real^2)layout) /\
                x IN tr_tensor_layout_fmt (L:(real^2)layout) /\
                y IN tr_tensor_layout_fmt L /\
                a IN tr_tensor_layout_fmt (N:(real^2)layout) /\
                b IN tr_tensor_layout_fmt N /\
                (Sy:idx->bool) (ixpair (ixpair x z) a) /\
                Sy (ixpair (ixpair y z) b) /\ (P:idx->bool) (group_div GX x y)
                ==> x = y /\ a = b`
  (LABEL_TAC "un") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "sub" (MP_TAC o SPECL
      [`x:idx`; `z:idx`; `a:idx`; `y:idx`; `z:idx`; `b:idx`]) THEN
    ASM_SMT_TAC[GROUP_DIV; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:idx. x IN tr_tensor_layout_fmt (L:(real^2)layout)
                        ==> group_div GX x x = group_id GX`
  (LABEL_TAC "refl") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `group_carrier (GX:idx group) = tr_tensor_layout_fmt (L:(real^2)layout)`;
    ASSUME `group_carrier (GZ:idx group) = tr_tensor_layout_fmt (M:(real^2)layout)`;
    ASSUME `group_carrier (GA:idx group) = tr_tensor_layout_fmt (N:(real^2)layout)`]) THEN
  REWRITE_TAC[tr_tensor_robust_can_route; tr_tensor_robust_is_route] THEN
  EXISTS_TAC `\p:idx. ?a. a IN tr_tensor_layout_fmt (N:(real^2)layout) /\
                          (Sy:idx->bool) (ixpair p a)` THEN
  ASM_SMT_TAC[tr_tensor_robust_pays; TR_TENSOR_ROBUST_PAYS_PROJECTED; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IN_IXPROD]);;

let TR_TENSOR_ROBUST_TPI_NE_ZERO = prove
 (`!(J:B->bool) (TT:B->idx->complex) x.
        FINITE J
        ==> (~(tr_tensor_tpi complex_ring J TT x = Cx(&0)) <=>
             !i. i IN J ==> ~(TT i (ixapp J x i) = Cx(&0)))`,
  ASM_SMT_TAC[TR_TENSOR_TPI_APPLY; COMPLEX_RING_PRODUCT; CPRODUCT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Parallel repetition of the route of an amplifier.                         *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_ROBUST_TRANSPOSE_LEMMA = prove
 (`!(J:B->bool) (K:C->bool) (A:B->C->idx->bool).
        FINITE J /\ FINITE K
        ==> BIJ (\x. ixfun K (\k. ixfun J (\j. ixapp K (ixapp J x j) k)))
                (ixpi J (\j. ixpi K (\k. A j k)))
                (ixpi K (\k. ixpi J (\j. A j k)))`,
  REPEAT STRIP_TAC THEN
  TR_IX_BIJ_TAC
   `\y. ixfun (J:B->bool) (\j. ixfun (K:C->bool) (\k. ixapp J (ixapp K y k) j))`);;

let TR_TENSOR_ROBUST_CAN_ROUTE_POW_LEMMA = prove
 (`!(L0:(real^2)layout) P0 r0 M0 Q0 c n.
        tr_tensor_robust_can_route L0 P0 r0 M0 Q0 c
        ==> tr_tensor_robust_can_route
              (tr_tensor_layout_pi {i | i < n} (\k. L0))
              (\x. !k. k < n ==> P0 (ixapp {i | i < n} x k))
              (\x y. !k. k < n ==> r0 (ixapp {i | i < n} x k)
                                      (ixapp {i | i < n} y k))
              (tr_tensor_layout_pi {i | i < n} (\k. M0))
              (\z. !k. k < n ==> Q0 (ixapp {i | i < n} z k))
              (&n * c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{i:num | i < n}`; `\k:num. L0:(real^2)layout`;
                 `\k:num. P0:idx->bool`; `\k:num. r0:idx->idx->bool`;
                 `\k:num. M0:(real^2)layout`; `\k:num. Q0:idx->bool`;
                 `\k:num. c:real`] TR_TENSOR_ROBUST_CAN_ROUTE_PI) THEN
  ASM_SMT_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_ROBUST_CAN_ROUTE_REINDEX_ALT = prove
 (`!(L:(real^2)layout) P r M Q c.
        tr_tensor_robust_can_route L P r M Q c
        ==> !(L':(real^2)layout) P' r' (M':(real^2)layout) Q' e g.
              BIJ e (tr_tensor_layout_fmt L') (tr_tensor_layout_fmt L) /\
              tr_tensor_layout_local L' L e /\ tr_tensor_layout_local M' M g /\
              (!x. x IN tr_tensor_layout_fmt L' ==> (P' x <=> P (e x))) /\
              (!x y. x IN tr_tensor_layout_fmt L' /\ y IN tr_tensor_layout_fmt L' /\
                     r' x y ==> r (e x) (e y)) /\
              (!z. z IN tr_tensor_layout_fmt M' ==> (Q' z <=> Q (g z)))
              ==> tr_tensor_robust_can_route L' P' r' M' Q' c`,
  ASM_SMT_TAC[TR_TENSOR_ROBUST_CAN_ROUTE_REINDEX]);;

let TR_TENSOR_ROBUST_AMPLIFIER_POW_ROUTE = prove
 (`!(L:(real^2)layout) (Y:idx->complex) r (W:(real^2)wires) (U:idx->bool)
    (H:idx->bool) (place:idx->real^2->real^2) c n.
        FINITE U /\ FINITE H /\
        tr_tensor_robust_can_route
          (tr_tensor_layout_pi U (\u. tr_tensor_layout_map L (place u)))
          (\x. !u. u IN U ==> ~(Y (ixapp U x u) = Cx(&0)))
          (\x y. !u. u IN U ==> r (ixapp U x u) (ixapp U y u))
          (tr_tensor_layout_pi H (\h. tr_tensor_wires_layout W))
          (\x. !h. h IN H
                   ==> ~(tr_tensor_wires_tensor complex_ring W (ixapp H x h) =
                         Cx(&0)))
          c
        ==> tr_tensor_robust_can_route
              (tr_tensor_layout_pi U
                 (\u. tr_tensor_layout_map (tr_tensor_layout_pow L n) (place u)))
              (\x. !u. u IN U
                       ==> ~(tr_tensor_tpow complex_ring Y n (ixapp U x u) =
                             Cx(&0)))
              (\x y. !u k. u IN U /\ k < n
                           ==> r (ixapp {i | i < n} (ixapp U x u) k)
                                 (ixapp {i | i < n} (ixapp U y u) k))
              (tr_tensor_layout_pi ({i | i < n} CROSS H)
                 (\h. tr_tensor_wires_layout W))
              (\z. !h. h IN {i | i < n} CROSS H
                       ==> ~(tr_tensor_wires_tensor complex_ring W
                               (ixapp ({i | i < n} CROSS H) z h) = Cx(&0)))
              (&n * c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP TR_TENSOR_ROBUST_CAN_ROUTE_POW_LEMMA) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP TR_TENSOR_ROBUST_CAN_ROUTE_REINDEX_ALT) THEN
  EXISTS_TAC `\x. ixfun {i:num | i < n}
                    (\k. ixfun (U:idx->bool) (\u. ixapp {i | i < n} (ixapp U x u) k))` THEN
  EXISTS_TAC `\z. ixfun {i:num | i < n}
                    (\k. ixfun (H:idx->bool) (\h. ixapp ({i | i < n} CROSS H) z (k,h)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_REL_POW;
                 FINITE_NUMSEG_LT] THEN
    TR_IX_BIJ_TAC
     `\y. ixfun (U:idx->bool)
            (\u. ixfun {i:num | i < n} (\k. ixapp U (ixapp {i | i < n} y k) u))`;
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_MAP;
                 TR_TENSOR_LAYOUT_REL_POW; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPOW];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI; FINITE_NUMSEG_LT;
                 FINITE_CROSS; IN_CROSS; TR_BASIC_IXAPP_IXFUN;
                 TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IN_IXPI];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN BETA_TAC THEN
       ASM_SIMP_TAC[tr_tensor_tpow; TR_TENSOR_ROBUST_TPI_NE_ZERO; FINITE_NUMSEG_LT; IN_ELIM_THM;
         TR_BASIC_IXAPP_IXFUN] THEN
       MESON_TAC[];
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT; IN_ELIM_THM];
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN BETA_TAC THEN
       ASM_SIMP_TAC[FORALL_IN_CROSS; IN_ELIM_THM; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT] THEN
       MESON_TAC[]]);;

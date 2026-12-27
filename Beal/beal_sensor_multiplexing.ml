(* ========================================================================= *)
(* Bare taps at a vertical site, lists of them, and the protocol of          *)
(* multiplexed sensors: sheets (index J) carrying taps, sensors (index D)    *)
(* with N slots for windows on successive bands, and the page that says      *)
(* which sheet gets which slot.                                              *)
(*                                                                           *)
(* The types and constants (prefix beal_wp_).                                *)
(*   :beal_wp_bare_tap = (idx->idx->bool)#real                               *)
(*                                 a bare tap, the pair (f,h); validity      *)
(*                                 beal_wp_bare_tap X b                      *)
(*   beal_wp_bare_tap_f b, beal_wp_bare_tap_h b                              *)
(*                                 its two components                        *)
(*   beal_wp_bare_tap_mk X f h     the tap built from f and h                *)
(*   :beal_wp_tap_list = beal_wp_bare_tap->num                               *)
(*                                 a list of taps; validity                  *)
(*                                 beal_wp_tap_list X t                      *)
(*   beal_wp_tap_list_zero, beal_wp_tap_list_add s t,                        *)
(*   beal_wp_tap_list_sum X J f    zero, sums and finite sums of tap lists   *)
(*   beal_wp_tap_list_ask X f h    the list of the one tap built from f, h   *)
(*   beal_wp_tap_list_scale g t    the heights times g                       *)
(*   :beal_wp_mux                  a protocol, the tuple                     *)
(*                                 (off,tap,win,base,start,page,top);        *)
(*                                 validity beal_wp_mux k A J D N P          *)
(*   beal_wp_mux_off P, _tap P, _win P, _base P, _start P, _page P, _top P   *)
(*                                 its components                            *)
(*   beal_wp_mux_band P i j        the band for the given slot               *)
(*   beal_wp_mux_weight P i        the fee factor for a sensor               *)
(*   beal_wp_mux_scale P g d       vertical coordinates times g,             *)
(*                                 frequencies times d                       *)
(*   beal_wp_mux_eq J D N P P'     agreement on the sheets, the sensors      *)
(*                                 and the slots                             *)
(* Theorems: BEAL_WP_TAP_LIST_SCALE_ASK, BEAL_WP_TAP_LIST_INDUCT; the three  *)
(* conditions of a protocol BEAL_WP_MUX_OFF_POS, _START_GT, _PAGE_OFF; the   *)
(* components of a scaled protocol                                           *)
(* BEAL_WP_MUX_OFF_SCALE, _TAP_SCALE, _WIN_SCALE, _BASE_SCALE,               *)
(* _START_SCALE, _PAGE_SCALE, _TOP_SCALE.                                    *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A bare tap on X is given by a function f on X with values in any type   *)
(*   and a height h. One tap list holds taps whose functions have different  *)
(*   types of values (the identity of the assignments, projections,          *)
(*   residues), so that type cannot be a type variable. Every use of a bare  *)
(*   tap (beal_wp_tap_list_view, beal_wp_tap_list_read,                      *)
(*   beal_wp_tap_list_body) sees f only through its KERNEL on X, the         *)
(*   relation f x = f y. So the tap keeps the kernel:                        *)
(*   beal_wp_bare_tap_f b : idx->idx->bool is the CLASS FUNCTION of the tap, *)
(*   x |-> {y | y IN X /\ f x = f y}, a function on X with the same kernel   *)
(*   as f and with values in the type idx->bool; it                          *)
(*   is normalized (false outside X), so that taps are compared by           *)
(*   equality. beal_wp_bare_tap X b says that the relation is an             *)
(*   equivalence on X and false outside X. A tap is BUILT with               *)
(*   beal_wp_bare_tap_mk X f h for f:idx->B of ANY type B; two such taps     *)
(*   are equal iff the heights are equal and the functions have the same     *)
(*   kernel on X (BEAL_WP_BARE_TAP_MK_EQ). So functions with the same kernel *)
(*   give one tap, and a tap list counts them together.                      *)
(* - A tap list on X is a multiset of bare taps: the multiplicity function   *)
(*   with finite support (Beal/beal_window_price_support_multiset.ml), as    *)
(*   tests are; beal_wp_tap_list X t says that the support is finite and     *)
(*   consists of taps on X. The monoid and its finite sums follow            *)
(*   Beal/beal_window_price_test.ml: beal_wp_tap_list_sum X J f =            *)
(*   beal_cone_csum (beal_wp_tap_list_monoid X) J f, the pointwise nsum for  *)
(*   a finite family of valid lists (BEAL_WP_TAP_LIST_SUM_APPLY).            *)
(*   beal_wp_tap_list_scale g is beal_wp_multiset_map of the map on taps;    *)
(*   it is additive: BEAL_WP_TAP_LIST_SCALE_ZERO, _SCALE_ADD, _SCALE_SUM.    *)
(*   beal_wp_tap_list_ask takes the carrier X.                               *)
(* - A protocol is the tuple P = (off,tap,win,base,start,page,top) with the  *)
(*   validity predicate beal_wp_mux k A J D N P. K is the TYPE of the field  *)
(*   (k:K ring), as in Beal/beal_window_price_test.ml: the type              *)
(*   abbreviation beal_wp_mux contains the type variable K. The index sets   *)
(*   J and D are sets of idx and are NOT components of the tuple; a slot is  *)
(*   j:num with j < N; X is the carrier of A. The components are functions   *)
(*   that are only applied: not normalized; the predicate constrains them    *)
(*   on J, D and {j | j < N}. Finiteness of J and D is not part of the       *)
(*   predicate.                                                              *)
(* - Two protocols that agree on J, D and the slots are related by           *)
(*   beal_wp_mux_eq J D N P P'; equality of the tuples implies it.           *)
(* - The statements on beal_wp_mux_scale P g d that need it have &0 < d      *)
(*   (as for beal_band_scale).                                               *)
(* - BEAL_WP_TAP_LIST_INDUCT: the rule for ask is for f:idx->idx->bool       *)
(*   (every valid tap is beal_wp_bare_tap_mk X of its own class function,    *)
(*   BEAL_WP_BARE_TAP_MK_ETA); the rule for sums gives the typing of the     *)
(*   summands, and the conclusion is for valid lists (as                     *)
(*   BEAL_WP_TEST_INDUCT).                                                   *)
(* - Where only the finiteness of the support is used the hypothesis is      *)
(*   beal_wp_multiset t (BEAL_WP_TAP_LIST_MULTISET gives it), as in          *)
(*   Beal/beal_window_price_test.ml.                                         *)
(* Further statements: the components and the constructor of bare taps       *)
(* (BEAL_WP_BARE_TAP_MK_CLAUSES, _MK, _MK_ETA, _MK_EQ), the typing           *)
(* of tap lists and of their operations, the monoid and its sums (as for     *)
(* tests), BEAL_WP_MUX_TUPLE, the typing of the components of a protocol     *)
(* and of beal_wp_mux_scale, and the relation beal_wp_mux_eq.                *)
(* Inputs: Beal/beal_window_price_test.ml (:beal_wp_win, beal_wp_win,        *)
(* beal_wp_win_cut; with it Beal/beal_window_price_support_multiset.ml,      *)
(* Beal/beal_cone_support.ml, Beal/beal_cone_environment.ml,                 *)
(* Beal/beal_cut.ml and beal_cone_sector_mass); Beal/beal_sensor_slots.ml    *)
(* (beal_sens_band_at).                                                      *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 57 of the 70 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_test.ml";;
needs "Beal/beal_sensor_slots.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bare taps on X: a tap at a vertical site, without masks or cost           *)
(* adjustments. The pair (class function of f on X, height h).               *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_bare_tap",`:(idx->idx->bool)#real`);;

(* The class function x |-> {y | f x = f y} of the tap *)
let beal_wp_bare_tap_f = new_definition
 `beal_wp_bare_tap_f (b:beal_wp_bare_tap) = FST b`;;

let beal_wp_bare_tap_h = new_definition
 `beal_wp_bare_tap_h (b:beal_wp_bare_tap) = SND b`;;

(* Validity: the kernel is an equivalence relation on X, false outside X *)
let beal_wp_bare_tap = new_definition
 `beal_wp_bare_tap (X:idx->bool) (b:beal_wp_bare_tap) <=>
    (!x y. beal_wp_bare_tap_f b x y ==> x IN X /\ y IN X) /\
    (!x. x IN X ==> beal_wp_bare_tap_f b x x) /\
    (!x y. beal_wp_bare_tap_f b x y ==> beal_wp_bare_tap_f b y x) /\
    (!x y z. beal_wp_bare_tap_f b x y /\ beal_wp_bare_tap_f b y z
             ==> beal_wp_bare_tap_f b x z)`;;

(* The tap built from f and h, for f with values in any type *)
let beal_wp_bare_tap_mk = new_definition
 `beal_wp_bare_tap_mk (X:idx->bool) (f:idx->B) (h:real) =
    (((\x y. x IN X /\ y IN X /\ f x = f y),h):beal_wp_bare_tap)`;;

(* The components of a constructed tap *)
let BEAL_WP_BARE_TAP_MK_CLAUSES = prove
 (`!X (f:idx->B) h.
        beal_wp_bare_tap_f (beal_wp_bare_tap_mk X f h) =
        (\x y. x IN X /\ y IN X /\ f x = f y) /\
        beal_wp_bare_tap_h (beal_wp_bare_tap_mk X f h) = h`,
  REWRITE_TAC[beal_wp_bare_tap_f; beal_wp_bare_tap_h; beal_wp_bare_tap_mk]);;

(* Typing of the constructor *)
let BEAL_WP_BARE_TAP_MK = prove
 (`!X (f:idx->B) h. beal_wp_bare_tap X (beal_wp_bare_tap_mk X f h)`,
  ASM_SIMP_TAC[beal_wp_bare_tap; BEAL_WP_BARE_TAP_MK_CLAUSES]);;

(* A valid tap is built from its own components *)
let BEAL_WP_BARE_TAP_MK_ETA = prove
 (`!X b. beal_wp_bare_tap X b
         ==> beal_wp_bare_tap_mk X (beal_wp_bare_tap_f b)
                                   (beal_wp_bare_tap_h b) = b`,
  REWRITE_TAC[beal_wp_bare_tap; beal_wp_bare_tap_mk; beal_wp_bare_tap_f;
              beal_wp_bare_tap_h] THEN
  ASM_SMT_TAC[PAIR_EQ; FUN_EQ_THM]);;

(* Equality of constructed taps: equal heights, equal kernels on X *)
let BEAL_WP_BARE_TAP_MK_EQ = prove
 (`!X (f:idx->B) (f':idx->C) h h'.
        beal_wp_bare_tap_mk X f h = beal_wp_bare_tap_mk X f' h' <=>
        h = h' /\
        (!x y. x IN X /\ y IN X ==> (f x = f y <=> f' x = f' y))`,
  REWRITE_TAC[beal_wp_bare_tap_mk; PAIR_EQ; FUN_EQ_THM] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tap lists on X (multisets of bare taps) and their monoid.                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_tap_list",`:beal_wp_bare_tap->num`);;

let beal_wp_tap_list = new_definition
 `beal_wp_tap_list (X:idx->bool) (t:beal_wp_tap_list) <=>
    beal_wp_multiset t /\ (!b. ~(t b = 0) ==> beal_wp_bare_tap X b)`;;

(* A tap list is a multiset *)
let BEAL_WP_TAP_LIST_MULTISET = prove
 (`!X t. beal_wp_tap_list X t ==> beal_wp_multiset t`,
  SIMP_TAC[beal_wp_tap_list]);;

(* The zero tap list *)
let beal_wp_tap_list_zero = new_definition
 `beal_wp_tap_list_zero = ((\b. 0):beal_wp_tap_list)`;;

(* The sum of two tap lists *)
let beal_wp_tap_list_add = new_definition
 `beal_wp_tap_list_add (s:beal_wp_tap_list) (t:beal_wp_tap_list) =
    ((\b. s b + t b):beal_wp_tap_list)`;;

(* The monoid of the tap lists on X *)
let beal_wp_tap_list_monoid = new_definition
 `beal_wp_tap_list_monoid (X:idx->bool) =
    ({t | beal_wp_tap_list X t},
     (beal_wp_tap_list_add:
        beal_wp_tap_list->beal_wp_tap_list->beal_wp_tap_list),
     (beal_wp_tap_list_zero:beal_wp_tap_list))`;;

(* Finite sums of tap lists on X *)
let beal_wp_tap_list_sum = new_definition
 `beal_wp_tap_list_sum (X:idx->bool) (J:I->bool) (f:I->beal_wp_tap_list) =
    beal_cone_csum (beal_wp_tap_list_monoid X) J f`;;

(* Typing of zero and of sums; the tap lists on X are a commutative monoid *)
let BEAL_WP_TAP_LIST_ZERO = prove
 (`!X. beal_wp_tap_list X beal_wp_tap_list_zero`,
  REWRITE_TAC[beal_wp_tap_list; beal_wp_tap_list_zero;
              BEAL_WP_MULTISET_ZERO]);;

let BEAL_WP_TAP_LIST_ADD = prove
 (`!X s t.
        beal_wp_tap_list X s /\ beal_wp_tap_list X t
        ==> beal_wp_tap_list X (beal_wp_tap_list_add s t)`,
  REWRITE_TAC[beal_wp_tap_list; beal_wp_tap_list_add; ADD_EQ_0] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_ADD]);;

let BEAL_WP_TAP_LIST_MONOID = prove
 (`!X. beal_cone_cmonoid (beal_wp_tap_list_monoid X)`,
  GEN_TAC THEN
  ASM_SMT_TAC[beal_wp_tap_list_monoid; beal_cone_cmonoid; BEAL_WP_TAP_LIST_ZERO;
    BEAL_WP_TAP_LIST_ADD; beal_wp_tap_list_add;
    beal_wp_tap_list_zero; FUN_EQ_THM]);;

let BEAL_WP_TAP_LIST_SUM = prove
 (`!X (J:I->bool) f. beal_wp_tap_list X (beal_wp_tap_list_sum X J f)`,
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_MONOID; beal_wp_tap_list_sum;
    beal_wp_tap_list_monoid; BEAL_CONE_CSUM_IN]);;

(* The sum of a finite family of tap lists is the pointwise sum *)
let BEAL_WP_TAP_LIST_SUM_APPLY = prove
 (`!X (J:I->bool) f.
        FINITE J /\ (!j. j IN J ==> beal_wp_tap_list X (f j))
        ==> beal_wp_tap_list_sum X J f = (\b. nsum J (\j. f j b))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MP_TAC(SPEC_ALL BEAL_WP_TAP_LIST_MONOID) THEN
  REWRITE_TAC[beal_wp_tap_list_sum; beal_wp_tap_list_monoid] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:I`,`:K`] BEAL_CONE_CSUM_CLAUSES)) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[NSUM_CLAUSES; FORALL_IN_INSERT; IN_ELIM_THM;
    beal_wp_tap_list_zero; beal_wp_tap_list_add]);;

(* The sum over the empty set and over an insertion, for tap lists *)
let BEAL_WP_TAP_LIST_SUM_CLAUSES = prove
 (`!X. (!f:I->beal_wp_tap_list.
          beal_wp_tap_list_sum X {} f = beal_wp_tap_list_zero) /\
       (!x (f:I->beal_wp_tap_list) s.
          FINITE s
          ==> beal_wp_tap_list_sum X (x INSERT s) f =
              (if beal_wp_tap_list X (f x) ==> x IN s
               then beal_wp_tap_list_sum X s f
               else beal_wp_tap_list_add (f x) (beal_wp_tap_list_sum X s f)))`,
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_MONOID; beal_wp_tap_list_sum;
    beal_wp_tap_list_monoid; BEAL_CONE_CSUM_CLAUSES]);;

let BEAL_WP_TAP_LIST_SUM_EQ = prove
 (`!X (J:I->bool) f g.
        (!j. j IN J ==> f j = g j)
        ==> beal_wp_tap_list_sum X J f = beal_wp_tap_list_sum X J g`,
  ASM_SMT_TAC[beal_wp_tap_list_sum; beal_wp_tap_list_monoid; BEAL_CONE_CSUM_EQ;
    BEAL_WP_TAP_LIST_MONOID]);;

(* ------------------------------------------------------------------------- *)
(* ask and scale.                                                            *)
(* ------------------------------------------------------------------------- *)

(* The list of the one tap built from f and h *)
let beal_wp_tap_list_ask = new_definition
 `beal_wp_tap_list_ask (X:idx->bool) (f:idx->B) (h:real) =
    ((\b. if b = beal_wp_bare_tap_mk X f h then 1 else 0):beal_wp_tap_list)`;;

(* Scaling a tap list: heights times g *)
let beal_wp_tap_list_scale = new_definition
 `beal_wp_tap_list_scale (g:real) (t:beal_wp_tap_list) =
    beal_wp_multiset_map
      (\b:beal_wp_bare_tap. (beal_wp_bare_tap_f b,g * beal_wp_bare_tap_h b))
      t`;;

(* Typing of ask *)
let BEAL_WP_TAP_LIST_ASK = prove
 (`!X (f:idx->B) h. beal_wp_tap_list X (beal_wp_tap_list_ask X f h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_tap_list; beal_wp_tap_list_ask;
              BEAL_WP_MULTISET_SING] THEN
  ASM_SMT_TAC[BEAL_WP_BARE_TAP_MK]);;

(* Typing of scale *)
let BEAL_WP_TAP_LIST_SCALE = prove
 (`!X g t. beal_wp_tap_list X t
           ==> beal_wp_tap_list X (beal_wp_tap_list_scale g t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_tap_list; beal_wp_tap_list_scale] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP; beal_wp_bare_tap;
    beal_wp_bare_tap_f]);;

(* scale g is additive *)
let BEAL_WP_TAP_LIST_SCALE_ZERO = prove
 (`!g. beal_wp_tap_list_scale g beal_wp_tap_list_zero =
       beal_wp_tap_list_zero`,
  REWRITE_TAC[beal_wp_tap_list_scale; beal_wp_tap_list_zero;
              BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TAP_LIST_SCALE_ADD = prove
 (`!g s t.
        beal_wp_multiset s /\ beal_wp_multiset t
        ==> beal_wp_tap_list_scale g (beal_wp_tap_list_add s t) =
            beal_wp_tap_list_add (beal_wp_tap_list_scale g s)
                                 (beal_wp_tap_list_scale g t)`,
  SIMP_TAC[beal_wp_tap_list_scale; beal_wp_tap_list_add;
           BEAL_WP_MULTISET_MAP_ADD]);;

let BEAL_WP_TAP_LIST_SCALE_SUM = prove
 (`!X g (J:I->bool) t.
        FINITE J /\ (!j. j IN J ==> beal_wp_tap_list X (t j))
        ==> beal_wp_tap_list_scale g (beal_wp_tap_list_sum X J t) =
            beal_wp_tap_list_sum X J (\j. beal_wp_tap_list_scale g (t j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:idx->bool`; `J:I->bool`;
                 `\j:I. beal_wp_tap_list_scale g ((t:I->beal_wp_tap_list) j)`]
    BEAL_WP_TAP_LIST_SUM_APPLY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[BEAL_WP_TAP_LIST_SCALE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[BEAL_WP_TAP_LIST_SUM_APPLY;
    beal_wp_tap_list_scale] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_MAP_NSUM THEN
  ASM_MESON_TAC[BEAL_WP_TAP_LIST_MULTISET]);;

let BEAL_WP_TAP_LIST_SCALE_ASK = prove
 (`!X g (f:idx->B) h.
        beal_wp_tap_list_scale g (beal_wp_tap_list_ask X f h) =
        beal_wp_tap_list_ask X f (g * h)`,
  REWRITE_TAC[beal_wp_tap_list_scale; beal_wp_tap_list_ask;
    BEAL_WP_MULTISET_MAP_SING; beal_wp_bare_tap_mk; beal_wp_bare_tap_f;
    beal_wp_bare_tap_h]);;

(* Induction on tap lists. The rule for ask is for class functions (every    *)
(* valid tap is built from its own); the rule for sums gives the typing.     *)
let BEAL_WP_TAP_LIST_INDUCT = prove
 (`!X P. P beal_wp_tap_list_zero /\
         (!(f:idx->idx->bool) h. P (beal_wp_tap_list_ask X f h)) /\
         (!s t. beal_wp_tap_list X s /\ beal_wp_tap_list X t /\ P s /\ P t
                ==> P (beal_wp_tap_list_add s t))
         ==> !t. beal_wp_tap_list X t ==> P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_tap_list; IMP_CONJ] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    ASM_REWRITE_TAC[GSYM beal_wp_tap_list_zero];
    X_GEN_TAC `a:beal_wp_bare_tap` THEN
    DISCH_THEN(MP_TAC o SPEC `a:beal_wp_bare_tap`) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_WP_BARE_TAP_MK_ETA) THEN
    DISCH_THEN(fun th ->
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`beal_wp_bare_tap_f a`; `beal_wp_bare_tap_h a`]) THEN
      REWRITE_TAC[beal_wp_tap_list_ask; th]);
    ASM_SMT_TAC[beal_wp_tap_list_add; beal_wp_tap_list]]);;

(* ------------------------------------------------------------------------- *)
(* Protocols for multiplexed sensors. J indexes the sheets, each carrying    *)
(* taps; D indexes the sensors; each sensor has N slots for windows on       *)
(* different bands; page says which sheet gets which slot. The tuple         *)
(* (off,tap,win,base,start,page,top).                                        *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_mux",
 `:(idx->real)#(idx->beal_wp_tap_list)#(idx->beal_wp_win)#(idx->beal_band)#
   (idx->real)#(idx->num->idx)#(idx->num->real)`);;

let beal_wp_mux_off = new_definition
 `beal_wp_mux_off (P:beal_wp_mux) = FST P`;;

let beal_wp_mux_tap = new_definition
 `beal_wp_mux_tap (P:beal_wp_mux) = FST(SND P)`;;

let beal_wp_mux_win = new_definition
 `beal_wp_mux_win (P:beal_wp_mux) = FST(SND(SND P))`;;

let beal_wp_mux_base = new_definition
 `beal_wp_mux_base (P:beal_wp_mux) = FST(SND(SND(SND P)))`;;

let beal_wp_mux_start = new_definition
 `beal_wp_mux_start (P:beal_wp_mux) = FST(SND(SND(SND(SND P))))`;;

let beal_wp_mux_page = new_definition
 `beal_wp_mux_page (P:beal_wp_mux) = FST(SND(SND(SND(SND(SND P)))))`;;

let beal_wp_mux_top = new_definition
 `beal_wp_mux_top (P:beal_wp_mux) = SND(SND(SND(SND(SND(SND P)))))`;;

(* The components of a literal tuple *)
let BEAL_WP_MUX_TUPLE = prove
 (`!off tap (win:idx->beal_wp_win) base start page top.
        beal_wp_mux_off (off,tap,win,base,start,page,top) = off /\
        beal_wp_mux_tap (off,tap,win,base,start,page,top) = tap /\
        beal_wp_mux_win (off,tap,win,base,start,page,top) = win /\
        beal_wp_mux_base (off,tap,win,base,start,page,top) = base /\
        beal_wp_mux_start (off,tap,win,base,start,page,top) = start /\
        beal_wp_mux_page (off,tap,win,base,start,page,top) = page /\
        beal_wp_mux_top (off,tap,win,base,start,page,top) = top`,
  REWRITE_TAC[beal_wp_mux_off; beal_wp_mux_tap; beal_wp_mux_win;
              beal_wp_mux_base; beal_wp_mux_start; beal_wp_mux_page;
              beal_wp_mux_top]);;

(* Validity: the typing of the components and the three conditions           *)
(* BEAL_WP_MUX_OFF_POS, _START_GT, _PAGE_OFF                                 *)
let beal_wp_mux = new_definition
 `beal_wp_mux (k:K ring) (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
              (P:beal_wp_mux) <=>
    (!s. s IN J ==> &0 < beal_wp_mux_off P s) /\
    (!s. s IN J
         ==> beal_wp_tap_list (beal_cone_env_carrier A) (beal_wp_mux_tap P s)) /\
    (!i. i IN D ==> beal_wp_win k A (beal_wp_mux_win P i)) /\
    (!i. i IN D ==> &N < beal_wp_mux_start P i) /\
    (!i (j:num). i IN D /\ j < N ==> beal_wp_mux_page P i j IN J) /\
    (!i (j:num). i IN D /\ j < N
                 ==> beal_wp_mux_off P (beal_wp_mux_page P i j) =
                     beal_wp_mux_start P i - &j)`;;

let BEAL_WP_MUX_OFF_POS = prove
 (`!(k:K ring) A J D (N:num) P s.
        beal_wp_mux k A J D N P /\ s IN J ==> &0 < beal_wp_mux_off P s`,
  SIMP_TAC[beal_wp_mux]);;

(* Typing of the component tap *)
let BEAL_WP_MUX_TAP = prove
 (`!(k:K ring) A J D (N:num) P s.
        beal_wp_mux k A J D N P /\ s IN J
        ==> beal_wp_tap_list (beal_cone_env_carrier A) (beal_wp_mux_tap P s)`,
  SIMP_TAC[beal_wp_mux]);;

(* Typing of the component win *)
let BEAL_WP_MUX_WIN = prove
 (`!(k:K ring) A J D (N:num) P i.
        beal_wp_mux k A J D N P /\ i IN D
        ==> beal_wp_win k A (beal_wp_mux_win P i)`,
  SIMP_TAC[beal_wp_mux]);;

let BEAL_WP_MUX_START_GT = prove
 (`!(k:K ring) A J D (N:num) P i.
        beal_wp_mux k A J D N P /\ i IN D ==> &N < beal_wp_mux_start P i`,
  SIMP_TAC[beal_wp_mux]);;

(* Typing of the component page *)
let BEAL_WP_MUX_PAGE = prove
 (`!(k:K ring) A J D (N:num) P i (j:num).
        beal_wp_mux k A J D N P /\ i IN D /\ j < N
        ==> beal_wp_mux_page P i j IN J`,
  SIMP_TAC[beal_wp_mux]);;

let BEAL_WP_MUX_PAGE_OFF = prove
 (`!(k:K ring) A J D (N:num) P i (j:num).
        beal_wp_mux k A J D N P /\ i IN D /\ j < N
        ==> beal_wp_mux_off P (beal_wp_mux_page P i j) =
            beal_wp_mux_start P i - &j`,
  SIMP_TAC[beal_wp_mux]);;

(* The band for the given slot *)
let beal_wp_mux_band = new_definition
 `beal_wp_mux_band (P:beal_wp_mux) (i:idx) (j:num) =
    beal_sens_band_at (beal_wp_mux_base P i) j`;;

(* The fee factor for a sensor *)
let beal_wp_mux_weight = new_definition
 `beal_wp_mux_weight (P:beal_wp_mux) (i:idx) =
    beal_cone_sector_mass (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i))) /
    beal_band_lo (beal_wp_mux_base P i)`;;

(* Multiply vertical coordinates by g, frequencies by d *)
let beal_wp_mux_scale = new_definition
 `beal_wp_mux_scale (P:beal_wp_mux) (g:real) (d:real) =
    ((beal_wp_mux_off P,
      (\s. beal_wp_tap_list_scale g (beal_wp_mux_tap P s)),
      beal_wp_mux_win P,
      (\i. beal_band_scale (beal_wp_mux_base P i) d),
      beal_wp_mux_start P,
      beal_wp_mux_page P,
      (\i (j:num). g * beal_wp_mux_top P i j)):beal_wp_mux)`;;

(* Typing of scale *)
let BEAL_WP_MUX_SCALE = prove
 (`!(k:K ring) A J D (N:num) P g d.
        beal_wp_mux k A J D N P
        ==> beal_wp_mux k A J D N (beal_wp_mux_scale P g d)`,
  ASM_SMT_TAC[beal_wp_mux; beal_wp_mux_scale; BEAL_WP_MUX_TUPLE;
    BEAL_WP_TAP_LIST_SCALE]);;

let BEAL_WP_MUX_OFF_SCALE = prove
 (`!(P:beal_wp_mux) g d.
        beal_wp_mux_off (beal_wp_mux_scale P g d) = beal_wp_mux_off P`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

let BEAL_WP_MUX_TAP_SCALE = prove
 (`!(P:beal_wp_mux) g d s.
        beal_wp_mux_tap (beal_wp_mux_scale P g d) s =
        beal_wp_tap_list_scale g (beal_wp_mux_tap P s)`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

let BEAL_WP_MUX_WIN_SCALE = prove
 (`!(P:beal_wp_mux) g d.
        beal_wp_mux_win (beal_wp_mux_scale P g d) = beal_wp_mux_win P`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

let BEAL_WP_MUX_BASE_SCALE = prove
 (`!(P:beal_wp_mux) g d i.
        beal_wp_mux_base (beal_wp_mux_scale P g d) i =
        beal_band_scale (beal_wp_mux_base P i) d`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

let BEAL_WP_MUX_START_SCALE = prove
 (`!(P:beal_wp_mux) g d.
        beal_wp_mux_start (beal_wp_mux_scale P g d) = beal_wp_mux_start P`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

let BEAL_WP_MUX_PAGE_SCALE = prove
 (`!(P:beal_wp_mux) g d.
        beal_wp_mux_page (beal_wp_mux_scale P g d) = beal_wp_mux_page P`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

let BEAL_WP_MUX_TOP_SCALE = prove
 (`!(P:beal_wp_mux) g d i (j:num).
        beal_wp_mux_top (beal_wp_mux_scale P g d) i j =
        g * beal_wp_mux_top P i j`,
  REWRITE_TAC[beal_wp_mux_scale; BEAL_WP_MUX_TUPLE]);;

(* ------------------------------------------------------------------------- *)
(* Equality of protocols on their domain: agreement on the sheets, the       *)
(* sensors and the slots. Equality of the tuples implies it.                 *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_eq = new_definition
 `beal_wp_mux_eq (J:idx->bool) (D:idx->bool) (N:num)
                 (P:beal_wp_mux) (P':beal_wp_mux) <=>
    (!s. s IN J
         ==> beal_wp_mux_off P s = beal_wp_mux_off P' s /\
             beal_wp_mux_tap P s = beal_wp_mux_tap P' s) /\
    (!i. i IN D
         ==> beal_wp_mux_win P i = beal_wp_mux_win P' i /\
             beal_wp_mux_base P i = beal_wp_mux_base P' i /\
             beal_wp_mux_start P i = beal_wp_mux_start P' i) /\
    (!i (j:num). i IN D /\ j < N
                 ==> beal_wp_mux_page P i j = beal_wp_mux_page P' i j /\
                     beal_wp_mux_top P i j = beal_wp_mux_top P' i j)`;;

type_invention_error := false;;

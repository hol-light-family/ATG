(* ========================================================================= *)
(* The vocabulary of tests:                                                  *)
(* taps and windows on an environment, commands, tests (multisets of         *)
(* commands with tops), their pullback, scaling, discount and fee, and the   *)
(* predicates beal_wp_test_all, _taps, _pure, _covered.                      *)
(*                                                                           *)
(*   beal_wp_psi z                 the function psi (its argument in the     *)
(*                                 fee of a window: lo / hi of the band)     *)
(*   :beal_wp_tap                  taps: beal_cut#(idx->K)#num (the triple   *)
(*                                 (cut,x,m)), validity beal_wp_tap k A t    *)
(*   beal_wp_tap_cut t, beal_wp_tap_x t, beal_wp_tap_m t                     *)
(*                                 the components of a tap                   *)
(*   beal_wp_tap_mk A c x m        the tap with the components c, x, m       *)
(*   :beal_wp_win                  windows: beal_cut#(idx->K)#K#real (the    *)
(*                                 tuple (cut,x,d,tau)), validity            *)
(*                                 beal_wp_win k A w                         *)
(*   beal_wp_win_cut w, beal_wp_win_x w, beal_wp_win_d w, beal_wp_win_tau w  *)
(*                                 the components of a window                *)
(*   beal_wp_win_mk A c x d ta     the window with the components c, x, d,   *)
(*                                 ta                                        *)
(*   :(K)beal_wp_cmd               commands: Beal_wp_cmd_tap t and           *)
(*                                 Beal_wp_cmd_win w D, validity             *)
(*                                 beal_wp_cmd k A c                         *)
(*   :beal_wp_test                 tests: (K)beal_wp_cmd#real->num,          *)
(*                                 validity beal_wp_test k A t               *)
(*   beal_wp_test_zero, beal_wp_test_add t t', beal_wp_test_sum k A J f      *)
(*                                 zero, sum and finite sums of tests        *)
(*   beal_wp_multiset_bind mm ff   the sum of a multiset mm of tests ff z    *)
(*   beal_wp_win_marker k A si x   the marker: the window on the full cut    *)
(*                                 of si with denominator 1 and discount 0   *)
(*   beal_wp_tap_pull E f t, beal_wp_win_pull E f w, beal_wp_cmd_pull E f c  *)
(*                                 pullbacks along f                         *)
(*   beal_wp_win_rms k A w         the intrinsic size term of the fee of w   *)
(*   beal_wp_cmd_fee k A c, beal_wp_cmd_discount c                           *)
(*                                 fee and discount of a command             *)
(*   beal_wp_test_run c h          the test with the single pair (c,h)       *)
(*   beal_wp_test_tap t h, beal_wp_test_win w D h                            *)
(*                                 the same for a tap, for a window with     *)
(*                                 the band D                                *)
(*   beal_wp_test_pull E f t, beal_wp_test_scale g t,                        *)
(*   beal_wp_test_discount kappa t, beal_wp_test_fee k A t                   *)
(*                                 pullback, scaling, discount and fee of a  *)
(*                                 test                                      *)
(*   beal_wp_test_all p t          all windows of t satisfy p                *)
(*   beal_wp_test_taps t           only taps                                 *)
(*   beal_wp_test_pure k t         trivial denominators and no requested     *)
(*                                 discount                                  *)
(*   beal_wp_test_covered k s t    no denominators outside the set s of      *)
(*                                 finite places                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - K is the type of the number field, k:K ring with number_field k; the    *)
(*   integers are ring_carrier (ring_of_integers k); a finite place is       *)
(*   v IN tr_arith_fin_place k, with the absolute value                      *)
(*   tr_arith_fin_place_abv k v (Tensor/tr_arith_place_defs.ml); the ring    *)
(*   homomorphisms from K to the complex numbers are complex_embeddings k.   *)
(*   An environment is A:beal_env, with its carrier                          *)
(*   beal_cone_env_carrier A.                                                *)
(* - A tap is the triple (cut,x,m) and a window the tuple (cut,x,d,tau).     *)
(*   The signal x:idx->K is NORMALIZED: it lies in EXTENSIONAL of the        *)
(*   carrier of A, so that taps with the same signal on the carrier are      *)
(*   equal. The validity predicates beal_wp_tap k A t and beal_wp_win k A w  *)
(*   hold the normalization, the integrality of x (and of d) and the         *)
(*   conditions (x is typed; d is not zero; tau is not negative). A tap or   *)
(*   a window is BUILT with beal_wp_tap_mk A c x m,                          *)
(*   beal_wp_win_mk A c x d ta, which restrict x to the carrier              *)
(*   (RESTRICTION); x may then be any lambda term.                           *)
(* - (K)beal_wp_cmd (define_type) is the type of raw commands; a command is  *)
(*   valid for A when its tap or window is.                                  *)
(* - A test is its multiplicity function t:(K)beal_wp_cmd#real->num on the   *)
(*   pairs (command, top): that (c,h) occurs in t is ~(t (c,h) = 0), and     *)
(*   beal_wp_test k A t says that the support is finite (beal_wp_multiset t, *)
(*   Beal/beal_window_price_support_multiset.ml) and consists of valid       *)
(*   commands. Equal tests are equal functions. Inclusion of tests (used by  *)
(*   later files) is !p. t p <= t' p.                                        *)
(* - The monoid of tests is pointwise addition; the finite sum is the        *)
(*   generic sum of Beal/beal_cone_support.ml, beal_wp_test_sum k A J f =    *)
(*   beal_cone_csum (beal_wp_test_monoid k A) J f, and for a finite family   *)
(*   of valid tests it is the pointwise nsum (BEAL_WP_TEST_SUM_APPLY).       *)
(*   TRAP: the theorems of Beal/beal_cone_support.ml name the type of the    *)
(*   index set K, which here is the type of the field: instantiate it        *)
(*   (INST_TYPE, the type I for K) before MATCH_MP, or use the statements    *)
(*   BEAL_WP_TEST_SUM_CLAUSES, _SUM_SING, _SUM_EQ, _SUM_ADD of this file.    *)
(* - Pull, scale, discount (maps of multisets) and fee (the sum of a map)    *)
(*   are beal_wp_multiset_map and beal_wp_multiset_sum of the support file;  *)
(*   that they are additive are the statements _ZERO, _ADD, _SUM.            *)
(* - beal_wp_test_covered k s t is for any set s of finite places: it needs  *)
(*   no finiteness.                                                          *)
(* - Junk. beal_wp_psi is defined with lib_rlog (Tensor/lib_real_log.ml); on *)
(*   0 < z < 1 it is the formula with log (BEAL_WP_PSI). In beal_wp_win_rms  *)
(*   the argument of log is at least 1 for all arguments (a sum of squares,  *)
(*   also for an empty or infinite carrier); the expectations are            *)
(*   sum / CARD (0 for an empty carrier); a finite carrier is a hypothesis   *)
(*   wherever it is needed.                                                  *)
(* - The pullbacks are defined for every f (beal_wp_tap_pull E f t); the     *)
(*   statements that need f to be local have beal_cone_env_local E A f.      *)
(* - Where only the finiteness of the support of a test is used, the         *)
(*   hypothesis is beal_wp_multiset t (it follows from beal_wp_test k A t    *)
(*   by BEAL_WP_TEST_MULTISET; k and A do not occur in such conclusions).    *)
(*   Statements without any hypothesis on t hold for all functions t (the    *)
(*   comment says why).                                                      *)
(* - BEAL_WP_TEST_INDUCT and _INDUCT2: the rules give the typing of the      *)
(*   commands and of the summands.                                           *)
(* - beal_wp_win_marker takes k (for the denominator 1) and A (for the       *)
(*   normalization); its typing needs number_field k (1 is not 0).           *)
(* Theorems. The conditions and the constructors of taps and windows         *)
(* (BEAL_WP_TAP_TYPED, BEAL_WP_WIN_TYPED, _NE, _NONNEG; BEAL_WP_TAP_MK,      *)
(* BEAL_WP_WIN_MK with _MK_CLAUSES), their extensionality                    *)
(* (BEAL_WP_TAP_EXT, BEAL_WP_WIN_EXT), the components of markers and of      *)
(* pullbacks (BEAL_WP_WIN_MARKER_CLAUSES, BEAL_WP_TAP_PULL_CLAUSES,          *)
(* BEAL_WP_WIN_PULL_CLAUSES), the typing of every operation, the monoid of   *)
(* tests (BEAL_WP_TEST_MONOID), the laws _ZERO, _ADD, _SUM of pull, scale,   *)
(* discount, fee (for pull, scale and fee also for the sum of a multiset of  *)
(* tests: _BIND),                                                            *)
(* BEAL_WP_PSI, BEAL_WP_TEST_SUM_APPLY, _SUM_CLAUSES, _SUM_SING, _SUM_EQ,    *)
(* _SUM_ADD, BEAL_WP_TEST_MULTISET, BEAL_WP_TEST_CMD, two facts on           *)
(* environments (BEAL_WP_ENV_TYPED_RESTRICTION, BEAL_WP_ENV_LOCAL_IN), and   *)
(* on tests BEAL_WP_TEST_PULL_RUN, _FEE_RUN, _INDUCT, _INDUCT2, _SCALE_RUN,  *)
(* _DISCOUNT_RUN, _SCALE_ONE, _PULL_SCALE, _ALL_ZERO,                        *)
(* _ALL_TAP, _ALL_WIN, _ALL_ADD, _ALL_SUM, _ALL_SCALE,                       *)
(* _TAPS_PURE, _PURE_DISCOUNT, _PURE_COVERED, _TAPS_FEE.                     *)
(* Inputs: Beal/beal_cut.ml (:beal_cut, beal_cut_i, _j, _full),              *)
(* Beal/beal_band.ml (:beal_band, beal_band_lo, _hi, _width),                *)
(* Beal/beal_cone_environment.ml (:beal_env, beal_cone_env_carrier, _typed,  *)
(* _local) with Beal/beal_cone_sector.ml (beal_cone_sector_mass),            *)
(* Beal/beal_cone_support.ml (beal_cone_csum),                               *)
(* Beal/beal_window_price_support_multiset.ml; also                          *)
(* euler_mascheroni (Multivariate/gamma.ml), lib_rlog                        *)
(* (Tensor/lib_real_log.ml), tr_arith_fin_place, _abv                        *)
(* (Tensor/tr_arith_place_defs.ml), complex_embeddings                       *)
(* (ANT/complex_embeddings.ml). The proofs use the support file and          *)
(* BEAL_CONE_ENV_REL_IN, _REL_REFL, _TYPED_COMP of                           *)
(* Beal/beal_cone_environment.ml. Arithmetic priority: real.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 114 of 124 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cut.ml";;
needs "Beal/beal_band.ml";;
needs "Beal/beal_cone_environment.ml";;
needs "Beal/beal_cone_support.ml";;
needs "Beal/beal_window_price_support_multiset.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The function psi: the multiplexed variant of psi, with the ratio          *)
(* lo / hi as argument.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_wp_psi = new_definition
 `beal_wp_psi (z:real) =
    (&1 - euler_mascheroni - lib_rlog(&1 - z) - z * lib_rlog z / (&1 - z)) /
    &2`;;

(* The formula with log, where its arguments are positive *)
let BEAL_WP_PSI = prove
 (`!z. &0 < z /\ z < &1
       ==> beal_wp_psi z =
           (&1 - euler_mascheroni - log(&1 - z) - z * log z / (&1 - z)) / &2`,
  ASM_SMT_TAC[beal_wp_psi; LIB_RLOG_POS]);;

(* ------------------------------------------------------------------------- *)
(* Two facts on environments used for the normalization: the relations of    *)
(* an environment live on its carrier.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_ENV_TYPED_RESTRICTION = prove
 (`!A si (x:idx->B).
        beal_cone_env_typed A si (RESTRICTION (beal_cone_env_carrier A) x) <=>
        beal_cone_env_typed A si x`,
  ASM_SMT_TAC[beal_cone_env_typed; RESTRICTION; BEAL_CONE_ENV_REL_IN]);;

let BEAL_WP_ENV_LOCAL_IN = prove
 (`!E A f y.
        beal_cone_env_local E A f /\ y IN beal_cone_env_carrier E
        ==> f y IN beal_cone_env_carrier A`,
  REWRITE_TAC[beal_cone_env_local] THEN
  MESON_TAC[BEAL_CONE_ENV_REL_IN; BEAL_CONE_ENV_REL_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Taps: the triple (cut,x,m); m = 0 denotes an exact tap.                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_tap",`:beal_cut#(idx->K)#num`);;

let beal_wp_tap_cut = new_definition
 `beal_wp_tap_cut (t:beal_wp_tap) = FST t`;;

let beal_wp_tap_x = new_definition
 `beal_wp_tap_x (t:beal_wp_tap) = FST(SND t)`;;

let beal_wp_tap_m = new_definition
 `beal_wp_tap_m (t:beal_wp_tap) = SND(SND t)`;;

(* The validity of a tap on A. The conjuncts: normalization of x             *)
(* (encoding); the values of x are integers of K; x is typed.                *)
let beal_wp_tap = new_definition
 `beal_wp_tap (k:K ring) (A:beal_env) (t:beal_wp_tap) <=>
    beal_wp_tap_x t IN EXTENSIONAL (beal_cone_env_carrier A) /\
    (!a. a IN beal_cone_env_carrier A
         ==> beal_wp_tap_x t a IN ring_carrier (ring_of_integers k)) /\
    beal_cone_env_typed A (beal_cut_i (beal_wp_tap_cut t)) (beal_wp_tap_x t)`;;

(* The constructor of taps; x is restricted to the carrier *)
let beal_wp_tap_mk = new_definition
 `beal_wp_tap_mk (A:beal_env) (c:beal_cut) (x:idx->K) (m:num) =
    ((c,RESTRICTION (beal_cone_env_carrier A) x,m):beal_wp_tap)`;;

let BEAL_WP_TAP_EXT = prove
 (`!(t:beal_wp_tap) t'.
        t = t' <=>
        beal_wp_tap_cut t = beal_wp_tap_cut t' /\
        beal_wp_tap_x t = beal_wp_tap_x t' /\
        beal_wp_tap_m t = beal_wp_tap_m t'`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_wp_tap_cut; beal_wp_tap_x; beal_wp_tap_m;
              PAIR_EQ]);;

let BEAL_WP_TAP_TYPED = prove
 (`!(k:K ring) A t.
        beal_wp_tap k A t
        ==> beal_cone_env_typed A (beal_cut_i (beal_wp_tap_cut t))
                                  (beal_wp_tap_x t)`,
  SIMP_TAC[beal_wp_tap]);;

(* The component x has values in the integers of K *)
let BEAL_WP_TAP_X_INTEGER = prove
 (`!(k:K ring) A t a.
        beal_wp_tap k A t /\ a IN beal_cone_env_carrier A
        ==> beal_wp_tap_x t a IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_wp_tap]);;

(* The components of a constructed tap *)
let BEAL_WP_TAP_MK_CLAUSES = prove
 (`!A c (x:idx->K) m.
        beal_wp_tap_cut (beal_wp_tap_mk A c x m) = c /\
        beal_wp_tap_x (beal_wp_tap_mk A c x m) =
        RESTRICTION (beal_cone_env_carrier A) x /\
        beal_wp_tap_m (beal_wp_tap_mk A c x m) = m`,
  REWRITE_TAC[beal_wp_tap_mk; beal_wp_tap_cut; beal_wp_tap_x; beal_wp_tap_m]);;

(* The constructor: a typed integral signal gives a tap *)
let BEAL_WP_TAP_MK = prove
 (`!(k:K ring) A c x m.
        (!a. a IN beal_cone_env_carrier A
             ==> x a IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) x
        ==> beal_wp_tap k A (beal_wp_tap_mk A c x m)`,
  ASM_SIMP_TAC[beal_wp_tap; BEAL_WP_TAP_MK_CLAUSES; RESTRICTION_IN_EXTENSIONAL;
    BEAL_WP_ENV_TYPED_RESTRICTION; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Windows: the tuple (cut,x,d,tau): the window on the integral signal x     *)
(* with denominator d and requested discount tau.                            *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_win",`:beal_cut#(idx->K)#K#real`);;

let beal_wp_win_cut = new_definition
 `beal_wp_win_cut (w:beal_wp_win) = FST w`;;

let beal_wp_win_x = new_definition
 `beal_wp_win_x (w:beal_wp_win) = FST(SND w)`;;

let beal_wp_win_d = new_definition
 `beal_wp_win_d (w:beal_wp_win) = FST(SND(SND w))`;;

let beal_wp_win_tau = new_definition
 `beal_wp_win_tau (w:beal_wp_win) = SND(SND(SND w))`;;

(* The validity of a window on A. The conjuncts: normalization of x          *)
(* (encoding); the values of x are integers of K; x is typed; d is an        *)
(* integer of K; d is not zero; tau is not negative.                         *)
let beal_wp_win = new_definition
 `beal_wp_win (k:K ring) (A:beal_env) (w:beal_wp_win) <=>
    beal_wp_win_x w IN EXTENSIONAL (beal_cone_env_carrier A) /\
    (!a. a IN beal_cone_env_carrier A
         ==> beal_wp_win_x w a IN ring_carrier (ring_of_integers k)) /\
    beal_cone_env_typed A (beal_cut_i (beal_wp_win_cut w)) (beal_wp_win_x w) /\
    beal_wp_win_d w IN ring_carrier (ring_of_integers k) /\
    ~(beal_wp_win_d w = ring_0 k) /\
    &0 <= beal_wp_win_tau w`;;

(* The constructor of windows; x is restricted to the carrier *)
let beal_wp_win_mk = new_definition
 `beal_wp_win_mk (A:beal_env) (c:beal_cut) (x:idx->K) (d:K) (ta:real) =
    ((c,RESTRICTION (beal_cone_env_carrier A) x,d,ta):beal_wp_win)`;;

let BEAL_WP_WIN_EXT = prove
 (`!(w:beal_wp_win) w'.
        w = w' <=>
        beal_wp_win_cut w = beal_wp_win_cut w' /\
        beal_wp_win_x w = beal_wp_win_x w' /\
        beal_wp_win_d w = beal_wp_win_d w' /\
        beal_wp_win_tau w = beal_wp_win_tau w'`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_wp_win_cut; beal_wp_win_x; beal_wp_win_d;
              beal_wp_win_tau; PAIR_EQ]);;

let BEAL_WP_WIN_TYPED = prove
 (`!(k:K ring) A w.
        beal_wp_win k A w
        ==> beal_cone_env_typed A (beal_cut_i (beal_wp_win_cut w))
                                  (beal_wp_win_x w)`,
  SIMP_TAC[beal_wp_win]);;

(* The component x has values in the integers of K *)
let BEAL_WP_WIN_X_INTEGER = prove
 (`!(k:K ring) A w a.
        beal_wp_win k A w /\ a IN beal_cone_env_carrier A
        ==> beal_wp_win_x w a IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_wp_win]);;

(* The component d is an integer of K *)
let BEAL_WP_WIN_D_INTEGER = prove
 (`!(k:K ring) A w.
        beal_wp_win k A w
        ==> beal_wp_win_d w IN ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_wp_win]);;

let BEAL_WP_WIN_NE = prove
 (`!(k:K ring) A w. beal_wp_win k A w ==> ~(beal_wp_win_d w = ring_0 k)`,
  SIMP_TAC[beal_wp_win]);;

let BEAL_WP_WIN_NONNEG = prove
 (`!(k:K ring) A w. beal_wp_win k A w ==> &0 <= beal_wp_win_tau w`,
  SIMP_TAC[beal_wp_win]);;

(* The components of a constructed window *)
let BEAL_WP_WIN_MK_CLAUSES = prove
 (`!A c (x:idx->K) d ta.
        beal_wp_win_cut (beal_wp_win_mk A c x d ta) = c /\
        beal_wp_win_x (beal_wp_win_mk A c x d ta) =
        RESTRICTION (beal_cone_env_carrier A) x /\
        beal_wp_win_d (beal_wp_win_mk A c x d ta) = d /\
        beal_wp_win_tau (beal_wp_win_mk A c x d ta) = ta`,
  REWRITE_TAC[beal_wp_win_mk; beal_wp_win_cut; beal_wp_win_x; beal_wp_win_d;
              beal_wp_win_tau]);;

(* The constructor: a typed integral signal, a nonzero integral denominator  *)
(* and a nonnegative discount give a window                                  *)
let BEAL_WP_WIN_MK = prove
 (`!(k:K ring) A c x d ta.
        (!a. a IN beal_cone_env_carrier A
             ==> x a IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A (beal_cut_i c) x /\
        d IN ring_carrier (ring_of_integers k) /\ ~(d = ring_0 k) /\
        &0 <= ta
        ==> beal_wp_win k A (beal_wp_win_mk A c x d ta)`,
  ASM_SIMP_TAC[beal_wp_win; BEAL_WP_WIN_MK_CLAUSES; RESTRICTION_IN_EXTENSIONAL;
    BEAL_WP_ENV_TYPED_RESTRICTION; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Commands: a tap, or a window with its band.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_CMD_INDUCT,BEAL_WP_CMD_RECURSION = define_type
 "beal_wp_cmd = Beal_wp_cmd_tap (beal_cut#(idx->K)#num)
              | Beal_wp_cmd_win (beal_cut#(idx->K)#K#real) beal_band";;

let BEAL_WP_CMD_DISTINCT = distinctness "beal_wp_cmd";;

(* The validity of a command on A *)
let beal_wp_cmd = define
 `(!(k:K ring) A t.
        beal_wp_cmd k A (Beal_wp_cmd_tap t) <=> beal_wp_tap k A t) /\
  (!(k:K ring) A w D.
        beal_wp_cmd k A (Beal_wp_cmd_win w D) <=> beal_wp_win k A w)`;;

(* ------------------------------------------------------------------------- *)
(* Tests: instructions for a joint measurement, multisets of pairs           *)
(* (command, top), as multiplicity functions on these pairs.                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_test",`:(K)beal_wp_cmd#real->num`);;

(* The validity of a test on A *)
let beal_wp_test = new_definition
 `beal_wp_test (k:K ring) (A:beal_env) (t:beal_wp_test) <=>
    beal_wp_multiset t /\
    (!c h. ~(t (c,h) = 0) ==> beal_wp_cmd k A c)`;;

(* A test is a multiset *)
let BEAL_WP_TEST_MULTISET = prove
 (`!(k:K ring) A t. beal_wp_test k A t ==> beal_wp_multiset t`,
  SIMP_TAC[beal_wp_test]);;

(* The commands of a test are valid *)
let BEAL_WP_TEST_CMD = prove
 (`!(k:K ring) A t c h.
        beal_wp_test k A t /\ ~(t (c,h) = 0) ==> beal_wp_cmd k A c`,
  REWRITE_TAC[beal_wp_test] THEN MESON_TAC[]);;

(* The zero test *)
let beal_wp_test_zero = new_definition
 `beal_wp_test_zero = ((\p. 0):beal_wp_test)`;;

(* The sum of two tests *)
let beal_wp_test_add = new_definition
 `beal_wp_test_add (t:beal_wp_test) (t':beal_wp_test) =
    ((\p. t p + t' p):beal_wp_test)`;;

(* The monoid of the tests on A *)
let beal_wp_test_monoid = new_definition
 `beal_wp_test_monoid (k:K ring) (A:beal_env) =
    ({t | beal_wp_test k A t},
     (beal_wp_test_add:beal_wp_test->beal_wp_test->beal_wp_test),
     (beal_wp_test_zero:beal_wp_test))`;;

(* Finite sums of tests on A *)
let beal_wp_test_sum = new_definition
 `beal_wp_test_sum (k:K ring) (A:beal_env) (J:I->bool) (f:I->beal_wp_test) =
    beal_cone_csum (beal_wp_test_monoid k A) J f`;;

(* Typing of zero and of sums; the tests on A are a commutative monoid *)
let BEAL_WP_TEST_ZERO = prove
 (`!(k:K ring) A. beal_wp_test k A beal_wp_test_zero`,
  REWRITE_TAC[beal_wp_test; beal_wp_test_zero; BEAL_WP_MULTISET_ZERO]);;

let BEAL_WP_TEST_ADD = prove
 (`!(k:K ring) A t t'.
        beal_wp_test k A t /\ beal_wp_test k A t'
        ==> beal_wp_test k A (beal_wp_test_add t t')`,
  ASM_SMT_TAC[beal_wp_test; beal_wp_test_add; BEAL_WP_MULTISET_ADD]);;

let BEAL_WP_TEST_MONOID = prove
 (`!(k:K ring) A. beal_cone_cmonoid (beal_wp_test_monoid k A)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_wp_test_monoid; beal_cone_cmonoid; IN_ELIM_THM;
    BEAL_WP_TEST_ZERO; BEAL_WP_TEST_ADD] THEN
  REWRITE_TAC[beal_wp_test_add; beal_wp_test_zero; FUN_EQ_THM] THEN
  REPEAT STRIP_TAC THEN ARITH_TAC);;

let BEAL_WP_TEST_SUM = prove
 (`!(k:K ring) A (J:I->bool) f.
        beal_wp_test k A (beal_wp_test_sum k A J f)`,
  ASM_SMT_TAC[BEAL_WP_TEST_MONOID; beal_wp_test_sum; beal_wp_test_monoid;
    BEAL_CONE_CSUM_IN]);;

(* The sum of a finite family of tests is the pointwise sum *)
let BEAL_WP_TEST_SUM_APPLY = prove
 (`!(k:K ring) A (J:I->bool) f.
        FINITE J /\ (!j. j IN J ==> beal_wp_test k A (f j))
        ==> beal_wp_test_sum k A J f = (\p. nsum J (\j. f j p))`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MP_TAC(SPEC_ALL BEAL_WP_TEST_MONOID) THEN
  REWRITE_TAC[beal_wp_test_sum; beal_wp_test_monoid] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:I`,`:K`] BEAL_CONE_CSUM_CLAUSES)) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[NSUM_CLAUSES; FORALL_IN_INSERT; IN_ELIM_THM; beal_wp_test_zero;
    beal_wp_test_add]);;

(* The sum over the empty set and over an insertion *)
let BEAL_WP_TEST_SUM_CLAUSES = prove
 (`!(k:K ring) A.
        (!f:I->beal_wp_test. beal_wp_test_sum k A {} f = beal_wp_test_zero) /\
        (!x (f:I->beal_wp_test) s.
            FINITE s
            ==> beal_wp_test_sum k A (x INSERT s) f =
                (if beal_wp_test k A (f x) ==> x IN s
                 then beal_wp_test_sum k A s f
                 else beal_wp_test_add (f x) (beal_wp_test_sum k A s f)))`,
  ASM_SMT_TAC[BEAL_WP_TEST_MONOID; beal_wp_test_sum; beal_wp_test_monoid;
    BEAL_CONE_CSUM_CLAUSES]);;

let BEAL_WP_TEST_SUM_SING = prove
 (`!(k:K ring) A (f:I->beal_wp_test) x.
        beal_wp_test k A (f x) ==> beal_wp_test_sum k A {x} f = f x`,
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; FINITE_SING; IN_SING; NSUM_SING; ETA_AX]);;

let BEAL_WP_TEST_SUM_EQ = prove
 (`!(k:K ring) A (J:I->bool) f g.
        (!j. j IN J ==> f j = g j)
        ==> beal_wp_test_sum k A J f = beal_wp_test_sum k A J g`,
  ASM_SMT_TAC[beal_wp_test_sum; beal_wp_test_monoid; BEAL_CONE_CSUM_EQ;
    BEAL_WP_TEST_MONOID]);;

let BEAL_WP_TEST_SUM_ADD = prove
 (`!(k:K ring) A (J:I->bool) f g.
        FINITE J /\
        (!j. j IN J ==> beal_wp_test k A (f j) /\ beal_wp_test k A (g j))
        ==> beal_wp_test_sum k A J (\j. beal_wp_test_add (f j) (g j)) =
            beal_wp_test_add (beal_wp_test_sum k A J f)
                             (beal_wp_test_sum k A J g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; BEAL_WP_TEST_ADD] THEN
  ASM_SIMP_TAC[beal_wp_test_add; NSUM_ADD]);;

(* The sum of a multiset mm of tests ff z is beal_wp_multiset_bind mm ff *)
(* Typing of the sum of a multiset of tests *)
let BEAL_WP_TEST_BIND = prove
 (`!(k:K ring) A (mm:Z->num) ff.
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_test k A (ff z))
        ==> beal_wp_test k A (beal_wp_multiset_bind mm ff)`,
  ASM_SMT_TAC[beal_wp_test; BEAL_WP_MULTISET_BIND; BEAL_WP_MULTISET_MEM_BIND]);;

(* ------------------------------------------------------------------------- *)
(* Markers and pullbacks.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The marker of x on the sector si *)
let beal_wp_win_marker = new_definition
 `beal_wp_win_marker (k:K ring) (A:beal_env) (si:beal_sector) (x:idx->K) =
    beal_wp_win_mk A (beal_cut_full si) x (ring_1 k) (&0)`;;

(* The components of a marker *)
let BEAL_WP_WIN_MARKER_CLAUSES = prove
 (`!(k:K ring) A si x.
        beal_wp_win_cut (beal_wp_win_marker k A si x) = beal_cut_full si /\
        beal_wp_win_x (beal_wp_win_marker k A si x) =
        RESTRICTION (beal_cone_env_carrier A) x /\
        beal_wp_win_d (beal_wp_win_marker k A si x) = ring_1 k /\
        beal_wp_win_tau (beal_wp_win_marker k A si x) = &0`,
  REWRITE_TAC[beal_wp_win_marker; BEAL_WP_WIN_MK_CLAUSES]);;

(* Typing of the marker (x typed on si) *)
let BEAL_WP_WIN_MARKER = prove
 (`!(k:K ring) A si x.
        number_field k /\
        (!a. a IN beal_cone_env_carrier A
             ==> x a IN ring_carrier (ring_of_integers k)) /\
        beal_cone_env_typed A si x
        ==> beal_wp_win k A (beal_wp_win_marker k A si x)`,
  ASM_SMT_TAC[beal_wp_win_marker; BEAL_WP_WIN_MK; BEAL_CUT_FULL_I; FIELD_NONTRIVIAL;
    NUMBER_FIELD_IMP_FIELD; RING_1; ring_of_integers;
    SUBRING_GENERATED]);;

(* The pullback of a tap along f *)
let beal_wp_tap_pull = new_definition
 `beal_wp_tap_pull (E:beal_env) (f:idx->idx) (t:beal_wp_tap) =
    beal_wp_tap_mk E (beal_wp_tap_cut t) (\y. beal_wp_tap_x t (f y))
                   (beal_wp_tap_m t)`;;

(* The components of the pullback of a tap *)
let BEAL_WP_TAP_PULL_CLAUSES = prove
 (`!E f (t:beal_wp_tap).
        beal_wp_tap_cut (beal_wp_tap_pull E f t) = beal_wp_tap_cut t /\
        beal_wp_tap_x (beal_wp_tap_pull E f t) =
        RESTRICTION (beal_cone_env_carrier E) (\y. beal_wp_tap_x t (f y)) /\
        beal_wp_tap_m (beal_wp_tap_pull E f t) = beal_wp_tap_m t`,
  REWRITE_TAC[beal_wp_tap_pull; BEAL_WP_TAP_MK_CLAUSES]);;

(* Typing of the pullback of a tap *)
let BEAL_WP_TAP_PULL = prove
 (`!(k:K ring) A E f t.
        beal_cone_env_local E A f /\ beal_wp_tap k A t
        ==> beal_wp_tap k E (beal_wp_tap_pull E f t)`,
  ASM_SMT_TAC[beal_wp_tap_pull; BEAL_WP_TAP_MK; BEAL_WP_TAP_X_INTEGER;
    BEAL_WP_ENV_LOCAL_IN; BEAL_CONE_ENV_TYPED_COMP; BEAL_WP_TAP_TYPED]);;

(* The pullback of a window along f *)
let beal_wp_win_pull = new_definition
 `beal_wp_win_pull (E:beal_env) (f:idx->idx) (w:beal_wp_win) =
    beal_wp_win_mk E (beal_wp_win_cut w) (\y. beal_wp_win_x w (f y))
                   (beal_wp_win_d w) (beal_wp_win_tau w)`;;

(* The components of the pullback of a window *)
let BEAL_WP_WIN_PULL_CLAUSES = prove
 (`!E f (w:beal_wp_win).
        beal_wp_win_cut (beal_wp_win_pull E f w) = beal_wp_win_cut w /\
        beal_wp_win_x (beal_wp_win_pull E f w) =
        RESTRICTION (beal_cone_env_carrier E) (\y. beal_wp_win_x w (f y)) /\
        beal_wp_win_d (beal_wp_win_pull E f w) = beal_wp_win_d w /\
        beal_wp_win_tau (beal_wp_win_pull E f w) = beal_wp_win_tau w`,
  REWRITE_TAC[beal_wp_win_pull; BEAL_WP_WIN_MK_CLAUSES]);;

(* Typing of the pullback of a window *)
let BEAL_WP_WIN_PULL = prove
 (`!(k:K ring) A E f w.
        beal_cone_env_local E A f /\ beal_wp_win k A w
        ==> beal_wp_win k E (beal_wp_win_pull E f w)`,
  ASM_SMT_TAC[beal_wp_win_pull; BEAL_WP_WIN_MK; BEAL_WP_WIN_X_INTEGER;
    BEAL_WP_ENV_LOCAL_IN; BEAL_CONE_ENV_TYPED_COMP; BEAL_WP_WIN_TYPED;
    BEAL_WP_WIN_D_INTEGER; BEAL_WP_WIN_NE; BEAL_WP_WIN_NONNEG]);;

(* The pullback of a command along f *)
let beal_wp_cmd_pull = define
 `(!E f (t:beal_wp_tap).
        beal_wp_cmd_pull E f (Beal_wp_cmd_tap t) =
        Beal_wp_cmd_tap (beal_wp_tap_pull E f t)) /\
  (!E f (w:beal_wp_win) D.
        beal_wp_cmd_pull E f (Beal_wp_cmd_win w D) =
        Beal_wp_cmd_win (beal_wp_win_pull E f w) D)`;;

(* Typing of the pullback of a command *)
let BEAL_WP_CMD_PULL = prove
 (`!(k:K ring) A E f c.
        beal_cone_env_local E A f /\ beal_wp_cmd k A c
        ==> beal_wp_cmd k E (beal_wp_cmd_pull E f c)`,
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd;
    beal_wp_cmd_pull; BEAL_WP_TAP_PULL; BEAL_WP_WIN_PULL]);;

(* ------------------------------------------------------------------------- *)
(* Fees and discounts of commands.                                           *)
(* ------------------------------------------------------------------------- *)

(* The intrinsic size term of the fee of a window. The expectations over     *)
(* the embeddings of K and over the carrier are sum / CARD.                  *)
let beal_wp_win_rms = new_definition
 `beal_wp_win_rms (k:K ring) (A:beal_env) (w:beal_wp_win) =
    log ((if beal_cut_j (beal_wp_win_cut w) = beal_cut_i (beal_wp_win_cut w)
          then &1 else &3) +
         exp (&2 * beal_wp_win_tau w) *
         sum (complex_embeddings k)
             (\sg. sum (beal_cone_env_carrier A)
                       (\a. norm (sg (ring_div k (beal_wp_win_x w a)
                                                 (beal_wp_win_d w))) pow 2) /
                   &(CARD (beal_cone_env_carrier A))) /
         &(CARD (complex_embeddings k))) / &2`;;

let beal_wp_cmd_fee = define
 `(!(k:K ring) A t. beal_wp_cmd_fee k A (Beal_wp_cmd_tap t) = &0) /\
  (!(k:K ring) A w D.
        beal_wp_cmd_fee k A (Beal_wp_cmd_win w D) =
        beal_cone_sector_mass (beal_cut_i (beal_wp_win_cut w)) *
        beal_band_width D *
        (beal_wp_psi (beal_band_lo D / beal_band_hi D) +
         beal_wp_win_rms k A w))`;;

let beal_wp_cmd_discount = define
 `(!t:beal_wp_tap. beal_wp_cmd_discount (Beal_wp_cmd_tap t) = &0) /\
  (!(w:beal_wp_win) D.
        beal_wp_cmd_discount (Beal_wp_cmd_win w D) =
        beal_wp_win_tau w / beal_band_hi D)`;;

(* ------------------------------------------------------------------------- *)
(* Tests: the operations.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The test with the single pair (c,h) *)
let beal_wp_test_run = new_definition
 `beal_wp_test_run (c:(K)beal_wp_cmd) (h:real) =
    ((\p. if p = (c,h) then 1 else 0):beal_wp_test)`;;

let beal_wp_test_tap = new_definition
 `beal_wp_test_tap (t:beal_wp_tap) (h:real) =
    beal_wp_test_run (Beal_wp_cmd_tap t) h`;;

let beal_wp_test_win = new_definition
 `beal_wp_test_win (w:beal_wp_win) (D:beal_band) (h:real) =
    beal_wp_test_run (Beal_wp_cmd_win w D) h`;;

(* The pullback of a test along f *)
let beal_wp_test_pull = new_definition
 `beal_wp_test_pull (E:beal_env) (f:idx->idx) (t:beal_wp_test) =
    (beal_wp_multiset_map (\p. beal_wp_cmd_pull E f (FST p),SND p) t
     :beal_wp_test)`;;

(* Scaling: the tops are multiplied by g *)
let beal_wp_test_scale = new_definition
 `beal_wp_test_scale (g:real) (t:beal_wp_test) =
    (beal_wp_multiset_map (\p. FST p,g * SND p) t:beal_wp_test)`;;

(* Discount: the tops are lowered by kappa times the discount of the command *)
let beal_wp_test_discount = new_definition
 `beal_wp_test_discount (kappa:real) (t:beal_wp_test) =
    (beal_wp_multiset_map
       (\p. FST p,SND p - kappa * beal_wp_cmd_discount (FST p)) t
     :beal_wp_test)`;;

(* The fee: the sum of the window fees, before multiplication by kappa *)
let beal_wp_test_fee = new_definition
 `beal_wp_test_fee (k:K ring) (A:beal_env) (t:beal_wp_test) =
    beal_wp_multiset_sum (\p. beal_wp_cmd_fee k A (FST p)) t`;;

(* All windows of t satisfy p *)
let beal_wp_test_all = new_definition
 `beal_wp_test_all (p:beal_wp_win->bool) (t:beal_wp_test) <=>
    !w D h. ~(t (Beal_wp_cmd_win w D,h) = 0) ==> p w`;;

(* Only taps *)
let beal_wp_test_taps = new_definition
 `beal_wp_test_taps (t:beal_wp_test) <=> beal_wp_test_all (\w. F) t`;;

(* Pure: trivial denominators and no requested discount *)
let beal_wp_test_pure = new_definition
 `beal_wp_test_pure (k:K ring) (t:beal_wp_test) <=>
    beal_wp_test_all
      (\w. beal_wp_win_d w = ring_1 k /\ beal_wp_win_tau w = &0) t`;;

(* Covered by s: no denominators outside the set s of finite places *)
let beal_wp_test_covered = new_definition
 `beal_wp_test_covered (k:K ring) (s:(K->bool)->bool) (t:beal_wp_test) <=>
    beal_wp_test_all
      (\w. !v. v IN tr_arith_fin_place k /\ ~(v IN s)
               ==> tr_arith_fin_place_abv k v (beal_wp_win_d w) = &1) t`;;

(* ------------------------------------------------------------------------- *)
(* Typing of the operations.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_RUN = prove
 (`!(k:K ring) A c h.
        beal_wp_cmd k A c ==> beal_wp_test k A (beal_wp_test_run c h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_test; beal_wp_test_run; BEAL_WP_MULTISET_SING] THEN
  ASM_SMT_TAC[]);;

let BEAL_WP_TEST_TAP = prove
 (`!(k:K ring) A t h.
        beal_wp_tap k A t ==> beal_wp_test k A (beal_wp_test_tap t h)`,
  SIMP_TAC[beal_wp_test_tap; BEAL_WP_TEST_RUN; beal_wp_cmd]);;

let BEAL_WP_TEST_WIN = prove
 (`!(k:K ring) A w D h.
        beal_wp_win k A w ==> beal_wp_test k A (beal_wp_test_win w D h)`,
  SIMP_TAC[beal_wp_test_win; BEAL_WP_TEST_RUN; beal_wp_cmd]);;

let BEAL_WP_TEST_PULL = prove
 (`!(k:K ring) A E f t.
        beal_cone_env_local E A f /\ beal_wp_test k A t
        ==> beal_wp_test k E (beal_wp_test_pull E f t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test; beal_wp_test_pull] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP; BEAL_WP_CMD_PULL]);;

let BEAL_WP_TEST_SCALE = prove
 (`!(k:K ring) A g t.
        beal_wp_test k A t ==> beal_wp_test k A (beal_wp_test_scale g t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test; beal_wp_test_scale] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP;
    EXISTS_PAIR_THM; PAIR_EQ] THEN ASM_MESON_TAC[]);;

let BEAL_WP_TEST_DISCOUNT = prove
 (`!(k:K ring) A kappa t.
        beal_wp_test k A t ==> beal_wp_test k A (beal_wp_test_discount kappa t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test; beal_wp_test_discount] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MULTISET_MAP; BEAL_WP_MULTISET_MEM_MAP;
    EXISTS_PAIR_THM; PAIR_EQ] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pull, scale, discount and fee are additive: the laws for zero, for the    *)
(* sum of two tests and for finite sums.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_PULL_ZERO = prove
 (`!E f. beal_wp_test_pull E f (beal_wp_test_zero:beal_wp_test) =
         beal_wp_test_zero`,
  REWRITE_TAC[beal_wp_test_pull; beal_wp_test_zero; BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TEST_PULL_ADD = prove
 (`!E f (t:beal_wp_test) t'.
        beal_wp_multiset t /\ beal_wp_multiset t'
        ==> beal_wp_test_pull E f (beal_wp_test_add t t') =
            beal_wp_test_add (beal_wp_test_pull E f t)
                             (beal_wp_test_pull E f t')`,
  SIMP_TAC[beal_wp_test_pull; beal_wp_test_add; BEAL_WP_MULTISET_MAP_ADD]);;

let BEAL_WP_TEST_PULL_SUM = prove
 (`!(k:K ring) A E f (J:I->bool) t.
        beal_cone_env_local E A f /\ FINITE J /\
        (!j. j IN J ==> beal_wp_test k A (t j))
        ==> beal_wp_test_pull E f (beal_wp_test_sum k A J t) =
            beal_wp_test_sum k E J (\j. beal_wp_test_pull E f (t j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:I. j IN J ==> beal_wp_test (k:K ring) E (beal_wp_test_pull E f (t j))`
  ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_WP_TEST_PULL]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY] THEN REWRITE_TAC[beal_wp_test_pull] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_MAP_NSUM THEN
  ASM_MESON_TAC[BEAL_WP_TEST_MULTISET]);;

let BEAL_WP_TEST_SCALE_ZERO = prove
 (`!g. beal_wp_test_scale g (beal_wp_test_zero:beal_wp_test) =
       beal_wp_test_zero`,
  REWRITE_TAC[beal_wp_test_scale; beal_wp_test_zero;
              BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TEST_SCALE_ADD = prove
 (`!g (t:beal_wp_test) t'.
        beal_wp_multiset t /\ beal_wp_multiset t'
        ==> beal_wp_test_scale g (beal_wp_test_add t t') =
            beal_wp_test_add (beal_wp_test_scale g t) (beal_wp_test_scale g t')`,
  SIMP_TAC[beal_wp_test_scale; beal_wp_test_add; BEAL_WP_MULTISET_MAP_ADD]);;

let BEAL_WP_TEST_SCALE_SUM = prove
 (`!(k:K ring) A g (J:I->bool) t.
        FINITE J /\ (!j. j IN J ==> beal_wp_test k A (t j))
        ==> beal_wp_test_scale g (beal_wp_test_sum k A J t) =
            beal_wp_test_sum k A J (\j. beal_wp_test_scale g (t j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; BEAL_WP_TEST_SCALE] THEN
  REWRITE_TAC[beal_wp_test_scale] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_MAP_NSUM THEN
  ASM_MESON_TAC[BEAL_WP_TEST_MULTISET]);;

let BEAL_WP_TEST_DISCOUNT_ZERO = prove
 (`!kappa. beal_wp_test_discount kappa (beal_wp_test_zero:beal_wp_test) =
           beal_wp_test_zero`,
  REWRITE_TAC[beal_wp_test_discount; beal_wp_test_zero;
              BEAL_WP_MULTISET_MAP_ZERO]);;

let BEAL_WP_TEST_DISCOUNT_ADD = prove
 (`!kappa (t:beal_wp_test) t'.
        beal_wp_multiset t /\ beal_wp_multiset t'
        ==> beal_wp_test_discount kappa (beal_wp_test_add t t') =
            beal_wp_test_add (beal_wp_test_discount kappa t)
                             (beal_wp_test_discount kappa t')`,
  SIMP_TAC[beal_wp_test_discount; beal_wp_test_add;
           BEAL_WP_MULTISET_MAP_ADD]);;

let BEAL_WP_TEST_DISCOUNT_SUM = prove
 (`!(k:K ring) A kappa (J:I->bool) t.
        FINITE J /\ (!j. j IN J ==> beal_wp_test k A (t j))
        ==> beal_wp_test_discount kappa (beal_wp_test_sum k A J t) =
            beal_wp_test_sum k A J (\j. beal_wp_test_discount kappa (t j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY; BEAL_WP_TEST_DISCOUNT] THEN
  REWRITE_TAC[beal_wp_test_discount] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_MAP_NSUM THEN
  ASM_MESON_TAC[BEAL_WP_TEST_MULTISET]);;

let BEAL_WP_TEST_FEE_ZERO = prove
 (`!(k:K ring) A. beal_wp_test_fee k A beal_wp_test_zero = &0`,
  REWRITE_TAC[beal_wp_test_fee; beal_wp_test_zero; BEAL_WP_MULTISET_SUM_ZERO]);;

let BEAL_WP_TEST_FEE_ADD = prove
 (`!(k:K ring) A t t'.
        beal_wp_multiset t /\ beal_wp_multiset t'
        ==> beal_wp_test_fee k A (beal_wp_test_add t t') =
            beal_wp_test_fee k A t + beal_wp_test_fee k A t'`,
  SIMP_TAC[beal_wp_test_fee; beal_wp_test_add; BEAL_WP_MULTISET_SUM_ADD]);;

let BEAL_WP_TEST_FEE_SUM = prove
 (`!(k:K ring) A (J:I->bool) t.
        FINITE J /\ (!j. j IN J ==> beal_wp_test k A (t j))
        ==> beal_wp_test_fee k A (beal_wp_test_sum k A J t) =
            sum J (\j. beal_wp_test_fee k A (t j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_TEST_SUM_APPLY] THEN
  REWRITE_TAC[beal_wp_test_fee] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_SUM_NSUM THEN
  ASM_MESON_TAC[BEAL_WP_TEST_MULTISET]);;

(* The same laws for the sum of a multiset of tests *)
(* pull of a multiset sum *)
let BEAL_WP_TEST_PULL_BIND = prove
 (`!E f (mm:Z->num) (ff:Z->beal_wp_test).
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_multiset (ff z))
        ==> beal_wp_test_pull E f (beal_wp_multiset_bind mm ff) =
            beal_wp_multiset_bind mm (\z. beal_wp_test_pull E f (ff z))`,
  SIMP_TAC[beal_wp_test_pull; BEAL_WP_MULTISET_MAP_BIND]);;

(* scale of a multiset sum *)
let BEAL_WP_TEST_SCALE_BIND = prove
 (`!g (mm:Z->num) (ff:Z->beal_wp_test).
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_multiset (ff z))
        ==> beal_wp_test_scale g (beal_wp_multiset_bind mm ff) =
            beal_wp_multiset_bind mm (\z. beal_wp_test_scale g (ff z))`,
  SIMP_TAC[beal_wp_test_scale; BEAL_WP_MULTISET_MAP_BIND]);;

(* fee of a multiset sum *)
let BEAL_WP_TEST_FEE_BIND = prove
 (`!(k:K ring) A (mm:Z->num) ff.
        beal_wp_multiset mm /\ (!z. ~(mm z = 0) ==> beal_wp_multiset (ff z))
        ==> beal_wp_test_fee k A (beal_wp_multiset_bind mm ff) =
            beal_wp_multiset_sum (\z. beal_wp_test_fee k A (ff z)) mm`,
  SIMP_TAC[beal_wp_test_fee; BEAL_WP_MULTISET_SUM_BIND]);;

(* ------------------------------------------------------------------------- *)
(* The theorems on tests.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_PULL_RUN = prove
 (`!E f (c:(K)beal_wp_cmd) h.
        beal_wp_test_pull E f (beal_wp_test_run c h) =
        beal_wp_test_run (beal_wp_cmd_pull E f c) h`,
  REWRITE_TAC[beal_wp_test_pull; beal_wp_test_run;
              BEAL_WP_MULTISET_MAP_SING]);;

let BEAL_WP_TEST_FEE_RUN = prove
 (`!(k:K ring) A c h.
        beal_wp_test_fee k A (beal_wp_test_run c h) = beal_wp_cmd_fee k A c`,
  REWRITE_TAC[beal_wp_test_fee; beal_wp_test_run;
              BEAL_WP_MULTISET_SUM_SING]);;

let BEAL_WP_TEST_INDUCT = prove
 (`!(k:K ring) A P.
        P beal_wp_test_zero /\
        (!c h. beal_wp_cmd k A c ==> P (beal_wp_test_run c h)) /\
        (!a b. beal_wp_test k A a /\ beal_wp_test k A b /\ P a /\ P b
               ==> P (beal_wp_test_add a b))
        ==> !t. beal_wp_test k A t ==> P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:beal_wp_test. beal_wp_multiset t ==> beal_wp_test (k:K ring) A t ==> P t`
   (fun th -> MESON_TAC[th; BEAL_WP_TEST_MULTISET]) THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM beal_wp_test_zero];
    REWRITE_TAC[FORALL_PAIR_THM; GSYM beal_wp_test_run] THEN
    ASM_SMT_TAC[beal_wp_test; beal_wp_test_run];
    ASM_SMT_TAC[beal_wp_test_add; beal_wp_test]]);;

let BEAL_WP_TEST_INDUCT2 = prove
 (`!(k:K ring) A P.
        P beal_wp_test_zero /\
        (!x h. beal_wp_tap k A x ==> P (beal_wp_test_tap x h)) /\
        (!x D h. beal_wp_win k A x ==> P (beal_wp_test_win x D h)) /\
        (!a b. beal_wp_test k A a /\ beal_wp_test k A b /\ P a /\ P b
               ==> P (beal_wp_test_add a b))
        ==> !t. beal_wp_test k A t ==> P t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC BEAL_WP_TEST_INDUCT THEN
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd; beal_wp_test_tap;
    beal_wp_test_win]);;

let BEAL_WP_TEST_SCALE_RUN = prove
 (`!g (c:(K)beal_wp_cmd) h.
        beal_wp_test_scale g (beal_wp_test_run c h) =
        beal_wp_test_run c (g * h)`,
  REWRITE_TAC[beal_wp_test_scale; beal_wp_test_run;
              BEAL_WP_MULTISET_MAP_SING]);;

let BEAL_WP_TEST_DISCOUNT_RUN = prove
 (`!kappa (c:(K)beal_wp_cmd) h.
        beal_wp_test_discount kappa (beal_wp_test_run c h) =
        beal_wp_test_run c (h - kappa * beal_wp_cmd_discount c)`,
  REWRITE_TAC[beal_wp_test_discount; beal_wp_test_run;
              BEAL_WP_MULTISET_MAP_SING]);;

(* Holds for every function t *)
let BEAL_WP_TEST_SCALE_ONE = prove
 (`!t:beal_wp_test. beal_wp_test_scale (&1) t = t`,
  REWRITE_TAC[beal_wp_test_scale; REAL_MUL_LID; BEAL_WP_MULTISET_MAP_ID]);;

let BEAL_WP_TEST_PULL_SCALE = prove
 (`!E f (t:beal_wp_test) g.
        beal_wp_multiset t
        ==> beal_wp_test_pull E f (beal_wp_test_scale g t) =
            beal_wp_test_scale g (beal_wp_test_pull E f t)`,
  SIMP_TAC[beal_wp_test_pull; beal_wp_test_scale; BEAL_WP_MULTISET_MAP_MAP]);;

let BEAL_WP_TEST_ALL_ZERO = prove
 (`!p. beal_wp_test_all p (beal_wp_test_zero:beal_wp_test)`,
  REWRITE_TAC[beal_wp_test_all; beal_wp_test_zero]);;

let BEAL_WP_TEST_ALL_TAP = prove
 (`!p (c:beal_wp_tap) h. beal_wp_test_all p (beal_wp_test_tap c h)`,
  REWRITE_TAC[beal_wp_test_all; beal_wp_test_tap; beal_wp_test_run;
              PAIR_EQ; BEAL_WP_CMD_DISTINCT]);;

let BEAL_WP_TEST_ALL_WIN = prove
 (`!p (w:beal_wp_win) D h.
        beal_wp_test_all p (beal_wp_test_win w D h) <=> p w`,
  ASM_SMT_TAC[beal_wp_test_all; beal_wp_test_win; beal_wp_test_run]);;

let BEAL_WP_TEST_ALL_ADD = prove
 (`!p (t:beal_wp_test) t'.
        beal_wp_test_all p (beal_wp_test_add t t') <=>
        beal_wp_test_all p t /\ beal_wp_test_all p t'`,
  REWRITE_TAC[beal_wp_test_all; beal_wp_test_add; ADD_EQ_0] THEN
  MESON_TAC[]);;

let BEAL_WP_TEST_ALL_SUM = prove
 (`!(k:K ring) A p (s:I->bool) f.
        FINITE s /\ (!i. i IN s ==> beal_wp_test k A (f i))
        ==> (beal_wp_test_all p (beal_wp_test_sum k A s f) <=>
             !i. i IN s ==> beal_wp_test_all p (f i))`,
  ASM_SMT_TAC[BEAL_WP_TEST_SUM_APPLY; beal_wp_test_all; NSUM_EQ_0_IFF]);;

(* BEAL_WP_TEST_ALL_SUM for the sum of a multiset of tests *)
let BEAL_WP_TEST_ALL_BIND = prove
 (`!p (mm:Z->num) (ff:Z->beal_wp_test).
        beal_wp_multiset mm
        ==> (beal_wp_test_all p (beal_wp_multiset_bind mm ff) <=>
             !z. ~(mm z = 0) ==> beal_wp_test_all p (ff z))`,
  ASM_SMT_TAC[beal_wp_test_all; BEAL_WP_MULTISET_MEM_BIND]);;

let BEAL_WP_TEST_ALL_SCALE = prove
 (`!p (t:beal_wp_test) g.
        beal_wp_multiset t
        ==> (beal_wp_test_all p (beal_wp_test_scale g t) <=>
             beal_wp_test_all p t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_test_all; beal_wp_test_scale] THEN
  ASM_SMT_TAC[BEAL_WP_MULTISET_MEM_MAP]);;

let BEAL_WP_TEST_TAPS_PURE = prove
 (`!(k:K ring) t. beal_wp_test_taps t ==> beal_wp_test_pure k t`,
  ASM_SIMP_TAC[beal_wp_test_taps; beal_wp_test_pure; beal_wp_test_all]);;

(* Holds for every function t: the map is the identity on the support *)
let BEAL_WP_TEST_PURE_DISCOUNT = prove
 (`!(k:K ring) t kappa.
        beal_wp_test_pure k t ==> beal_wp_test_discount kappa t = t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test_pure; beal_wp_test_all] THEN
  DISCH_TAC THEN REWRITE_TAC[beal_wp_test_discount] THEN
  TRANS_TAC EQ_TRANS `beal_wp_multiset_map (\p:(K)beal_wp_cmd#real. p) t` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[BEAL_WP_MULTISET_MAP_ID]] THEN
  MATCH_MP_TAC BEAL_WP_MULTISET_MAP_CONGR THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  ASM_SMT_TAC[BEAL_WP_CMD_INDUCT; beal_wp_cmd_discount]);;

let BEAL_WP_TEST_PURE_COVERED = prove
 (`!(k:K ring) t s.
        number_field k /\ beal_wp_test_pure k t
        ==> beal_wp_test_covered k s t`,
  ASM_SMT_TAC[beal_wp_test_pure; beal_wp_test_covered; beal_wp_test_all;
    ABSOLUTE_VALUE_1; TR_ARITH_FIN_PLACE_ABV; FIELD_NONTRIVIAL;
    NUMBER_FIELD_IMP_FIELD]);;

(* Holds for every function t: all terms vanish *)
let BEAL_WP_TEST_TAPS_FEE = prove
 (`!(k:K ring) A t. beal_wp_test_taps t ==> beal_wp_test_fee k A t = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_test_taps; beal_wp_test_all] THEN
  DISCH_TAC THEN REWRITE_TAC[beal_wp_test_fee; beal_wp_multiset_sum] THEN
  MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC[FORALL_PAIR_THM; IN_UNIV] THEN
  MATCH_MP_TAC BEAL_WP_CMD_INDUCT THEN
  ASM_REWRITE_TAC[beal_wp_cmd_fee; REAL_MUL_RZERO; REAL_MUL_LZERO]);;

type_invention_error := false;;

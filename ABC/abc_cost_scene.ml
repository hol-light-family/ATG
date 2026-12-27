(* ========================================================================= *)
(* The four price sites (ABC section 11.1). Horizontal gap 1 and long gap    *)
(* g; the auxiliary sites L0, M0 are the projections of L, M on the axis;    *)
(* the height t may be negative or zero (for the convexity argument of       *)
(* section 11.2).                                                            *)
(*                                                                           *)
(*   type abc_cost_scene                 the scenes (g,t)                    *)
(*   abc_cost_scene_g s                  the long gap g                      *)
(*   abc_cost_scene_height s             the height t                        *)
(*   abc_cost_scene_of g t               the scene with gap g and height t   *)
(*   abc_cost_scene_pt x y               the point (x,y) of the plane        *)
(*   abc_cost_scene_a s, _l s, _m s, _t s  the sites A, L, M, T              *)
(*   abc_cost_scene_sites s              the set of the four sites           *)
(*   abc_cost_scene_l0 s, _m0 s          the auxiliary sites L0, M0          *)
(*   abc_cost_scene_flat s, _flip s      s with the height 0, the height -t  *)
(*   abc_cost_scene_of_scale S           the scene (S pow 20, &1 / S pow 40) *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Validity is in the type: the elements of abc_cost_scene are the pairs   *)
(*   (g,t) with 1 <= g and -1 <= t <= 1 (ABC_COST_SCENE_GONE, _TH), so no    *)
(*   theorem needs a validity hypothesis. Accessors abc_cost_scene_g and     *)
(*   abc_cost_scene_height; abc_cost_scene_of g t builds a scene from valid  *)
(*   data (ABC_COST_SCENE_OF; unspecified otherwise).                        *)
(* - The height t is abc_cost_scene_height s; abc_cost_scene_t s is the      *)
(*   site T.                                                                 *)
(* - The plane is real^2 and the point (x,y) is vector[x;y]; the set of the  *)
(*   sites is a set of real^2 (FINITE: ABC_COST_SCENE_SITES_FINITE). A       *)
(*   membership in a closed interval is a <= x /\ x <= b.                    *)
(* - abc_cost_scene_a s, abc_cost_scene_l0 s and abc_cost_scene_m0 s do not  *)
(*   depend on the scene s.                                                  *)
(* - abc_cost_scene_of_scale: 1 <= S is the hypothesis of                    *)
(*   ABC_COST_SCENE_OF_SCALE; the scene is unspecified for S < 1.            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 46 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_flat_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_scene_tybij =
  let th = prove
   (`?p:real#real. &1 <= FST p /\ --(&1) <= SND p /\ SND p <= &1`,
    EXISTS_TAC `(&1,&0):real#real` THEN REWRITE_TAC[FST; SND] THEN
    REAL_ARITH_TAC) in
  new_type_definition "abc_cost_scene"
    ("abc_cost_scene_abs","abc_cost_scene_rep") th;;

let abc_cost_scene_g = new_definition
 `abc_cost_scene_g (s:abc_cost_scene) = FST(abc_cost_scene_rep s)`;;

let abc_cost_scene_height = new_definition
 `abc_cost_scene_height (s:abc_cost_scene) = SND(abc_cost_scene_rep s)`;;

let abc_cost_scene_of = new_definition
 `abc_cost_scene_of (g:real) (t:real) = abc_cost_scene_abs (g,t)`;;

let ABC_COST_SCENE_GONE = prove
 (`!s:abc_cost_scene. &1 <= abc_cost_scene_g s`,
  REWRITE_TAC[abc_cost_scene_g] THEN MESON_TAC[abc_cost_scene_tybij]);;

let ABC_COST_SCENE_TH = prove
 (`!s:abc_cost_scene.
        --(&1) <= abc_cost_scene_height s /\ abc_cost_scene_height s <= &1`,
  REWRITE_TAC[abc_cost_scene_height] THEN MESON_TAC[abc_cost_scene_tybij]);;

let ABC_COST_SCENE_OF = prove
 (`!g t. &1 <= g /\ --(&1) <= t /\ t <= &1
         ==> abc_cost_scene_g (abc_cost_scene_of g t) = g /\
             abc_cost_scene_height (abc_cost_scene_of g t) = t`,
  ASM_SMT_TAC[abc_cost_scene_g; abc_cost_scene_height; abc_cost_scene_of;
    abc_cost_scene_tybij]);;

(* ------------------------------------------------------------------------- *)
(* Points and sites.                                                         *)
(* ------------------------------------------------------------------------- *)

let abc_cost_scene_pt = new_definition
 `abc_cost_scene_pt (x:real) (y:real) = vector[x;y]:real^2`;;

let abc_cost_scene_a = new_definition
 `abc_cost_scene_a (s:abc_cost_scene) = abc_cost_scene_pt (--(&1)) (&0)`;;

let abc_cost_scene_l = new_definition
 `abc_cost_scene_l (s:abc_cost_scene) =
    abc_cost_scene_pt (&0) (abc_cost_scene_height s)`;;

let abc_cost_scene_m = new_definition
 `abc_cost_scene_m (s:abc_cost_scene) =
    abc_cost_scene_pt (&1) (abc_cost_scene_height s)`;;

let abc_cost_scene_t = new_definition
 `abc_cost_scene_t (s:abc_cost_scene) =
    abc_cost_scene_pt (&1 + abc_cost_scene_g s) (&0)`;;

let abc_cost_scene_sites = new_definition
 `abc_cost_scene_sites (s:abc_cost_scene) =
    {abc_cost_scene_a s, abc_cost_scene_l s, abc_cost_scene_m s,
     abc_cost_scene_t s}`;;

let abc_cost_scene_l0 = new_definition
 `abc_cost_scene_l0 (s:abc_cost_scene) = abc_cost_scene_pt (&0) (&0)`;;

let abc_cost_scene_m0 = new_definition
 `abc_cost_scene_m0 (s:abc_cost_scene) = abc_cost_scene_pt (&1) (&0)`;;

let abc_cost_scene_flat = new_definition
 `abc_cost_scene_flat (s:abc_cost_scene) =
    abc_cost_scene_of (abc_cost_scene_g s) (&0)`;;

let abc_cost_scene_flip = new_definition
 `abc_cost_scene_flip (s:abc_cost_scene) =
    abc_cost_scene_of (abc_cost_scene_g s) (--(abc_cost_scene_height s))`;;

let abc_cost_scene_of_scale = new_definition
 `abc_cost_scene_of_scale (S:real) =
    abc_cost_scene_of (S pow 20) (&1 / S pow 40)`;;

let ABC_COST_SCENE_FLAT = prove
 (`!s:abc_cost_scene.
        abc_cost_scene_g (abc_cost_scene_flat s) = abc_cost_scene_g s /\
        abc_cost_scene_height (abc_cost_scene_flat s) = &0`,
  ASM_SMT_TAC[abc_cost_scene_flat; ABC_COST_SCENE_OF; ABC_COST_SCENE_GONE]);;

let ABC_COST_SCENE_FLIP = prove
 (`!s:abc_cost_scene.
        abc_cost_scene_g (abc_cost_scene_flip s) = abc_cost_scene_g s /\
        abc_cost_scene_height (abc_cost_scene_flip s) =
        --(abc_cost_scene_height s)`,
  ASM_SMT_TAC[abc_cost_scene_flip; ABC_COST_SCENE_OF; ABC_COST_SCENE_GONE;
    ABC_COST_SCENE_TH]);;

let ABC_COST_SCENE_OF_SCALE = prove
 (`!S. &1 <= S
       ==> abc_cost_scene_g (abc_cost_scene_of_scale S) = S pow 20 /\
           abc_cost_scene_height (abc_cost_scene_of_scale S) = &1 / S pow 40`,
  ASM_SMT_TAC[abc_cost_scene_of_scale; ABC_COST_SCENE_OF; REAL_POW_LE_1; REAL_LE_DIV;
    REAL_LE_LDIV_EQ]);;

let ABC_COST_SCENE_A_MEM = prove
 (`!s. abc_cost_scene_a s IN abc_cost_scene_sites s`,
  REWRITE_TAC[abc_cost_scene_sites; IN_INSERT]);;

let ABC_COST_SCENE_L_MEM = prove
 (`!s. abc_cost_scene_l s IN abc_cost_scene_sites s`,
  REWRITE_TAC[abc_cost_scene_sites; IN_INSERT]);;

let ABC_COST_SCENE_M_MEM = prove
 (`!s. abc_cost_scene_m s IN abc_cost_scene_sites s`,
  REWRITE_TAC[abc_cost_scene_sites; IN_INSERT]);;

let ABC_COST_SCENE_T_MEM = prove
 (`!s. abc_cost_scene_t s IN abc_cost_scene_sites s`,
  REWRITE_TAC[abc_cost_scene_sites; IN_INSERT]);;

let ABC_COST_SCENE_SITES_NONEMPTY = prove
 (`!s. ~(abc_cost_scene_sites s = {})`,
  REWRITE_TAC[abc_cost_scene_sites; NOT_INSERT_EMPTY]);;

let ABC_COST_SCENE_SITES_FINITE = prove
 (`!s. FINITE (abc_cost_scene_sites s)`,
  REWRITE_TAC[abc_cost_scene_sites; FINITE_INSERT; FINITE_EMPTY]);;

let ABC_COST_SCENE_MID_L = prove
 (`!s. (&1 / &2) % abc_cost_scene_l s +
       (&1 / &2) % abc_cost_scene_l (abc_cost_scene_flip s) =
       abc_cost_scene_l (abc_cost_scene_flat s)`,
  ASM_SMT_TAC[abc_cost_scene_l; ABC_COST_SCENE_FLIP; ABC_COST_SCENE_FLAT;
    abc_cost_scene_pt; CART_EQ; DIMINDEX_2; VECTOR_ADD_COMPONENT;
    VECTOR_MUL_COMPONENT; VECTOR_2]);;

let ABC_COST_SCENE_MID_M = prove
 (`!s. (&1 / &2) % abc_cost_scene_m s +
       (&1 / &2) % abc_cost_scene_m (abc_cost_scene_flip s) =
       abc_cost_scene_m (abc_cost_scene_flat s)`,
  ASM_SMT_TAC[abc_cost_scene_m; ABC_COST_SCENE_FLIP; ABC_COST_SCENE_FLAT;
    abc_cost_scene_pt; CART_EQ; DIMINDEX_2; VECTOR_ADD_COMPONENT;
    VECTOR_MUL_COMPONENT; VECTOR_2]);;

(* ------------------------------------------------------------------------- *)
(* Distances.                                                                *)
(* ------------------------------------------------------------------------- *)

let ABC_COST_SCENE_DIST_PT = prove
 (`!x y x' y'.
        dist(abc_cost_scene_pt x y,abc_cost_scene_pt x' y') =
        sqrt((x' - x) pow 2 + (y' - y) pow 2)`,
  ASM_SMT_TAC[abc_cost_scene_pt; dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT;
    VECTOR_2]);;

let ABC_COST_SCENE_SQRT_LEMMA = prove
 (`!x y. &0 <= y /\ x = y pow 2 ==> sqrt x = y`,
  MESON_TAC[POW_2_SQRT]);;

let ABC_COST_SCENE_DIST_AT = prove
 (`!s. dist(abc_cost_scene_a s,abc_cost_scene_t s) = &2 + abc_cost_scene_g s`,
  ASM_SMT_TAC[abc_cost_scene_a; abc_cost_scene_t; ABC_COST_SCENE_DIST_PT;
    ABC_COST_SCENE_SQRT_LEMMA; ABC_COST_SCENE_GONE]);;

let ABC_COST_SCENE_DIST_LM = prove
 (`!s. dist(abc_cost_scene_l s,abc_cost_scene_m s) = &1`,
  ASM_SMT_TAC[abc_cost_scene_l; abc_cost_scene_m; ABC_COST_SCENE_DIST_PT;
    ABC_COST_SCENE_SQRT_LEMMA]);;

let ABC_COST_SCENE_DIST_AL0 = prove
 (`!s. dist(abc_cost_scene_a s,abc_cost_scene_l0 s) = &1`,
  ASM_SMT_TAC[abc_cost_scene_a; abc_cost_scene_l0; ABC_COST_SCENE_DIST_PT;
    ABC_COST_SCENE_SQRT_LEMMA]);;

let ABC_COST_SCENE_DIST_M0T = prove
 (`!s. dist(abc_cost_scene_m0 s,abc_cost_scene_t s) = abc_cost_scene_g s`,
  ASM_SMT_TAC[abc_cost_scene_m0; abc_cost_scene_t; ABC_COST_SCENE_DIST_PT;
    ABC_COST_SCENE_SQRT_LEMMA; ABC_COST_SCENE_GONE]);;

let ABC_COST_SCENE_DIST_AL = prove
 (`!s. dist(abc_cost_scene_a s,abc_cost_scene_l s) =
       sqrt(&1 + abc_cost_scene_height s pow 2)`,
  ASM_SMT_TAC[abc_cost_scene_a; abc_cost_scene_l; ABC_COST_SCENE_DIST_PT]);;

let ABC_COST_SCENE_DIST_MT = prove
 (`!s. dist(abc_cost_scene_m s,abc_cost_scene_t s) =
       sqrt(abc_cost_scene_g s pow 2 + abc_cost_scene_height s pow 2)`,
  ASM_SMT_TAC[abc_cost_scene_m; abc_cost_scene_t; ABC_COST_SCENE_DIST_PT]);;

let ABC_COST_SCENE_DIST_AM = prove
 (`!s. dist(abc_cost_scene_a s,abc_cost_scene_m s) =
       sqrt(&4 + abc_cost_scene_height s pow 2)`,
  ASM_SMT_TAC[abc_cost_scene_a; abc_cost_scene_m; ABC_COST_SCENE_DIST_PT]);;

let ABC_COST_SCENE_DIST_FLIP_AL = prove
 (`!s. dist(abc_cost_scene_a (abc_cost_scene_flip s),
            abc_cost_scene_l (abc_cost_scene_flip s)) =
       dist(abc_cost_scene_a s,abc_cost_scene_l s)`,
  REWRITE_TAC[ABC_COST_SCENE_DIST_AL; ABC_COST_SCENE_FLIP] THEN
  GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

let ABC_COST_SCENE_DIST_FLIP_MT = prove
 (`!s. dist(abc_cost_scene_m (abc_cost_scene_flip s),
            abc_cost_scene_t (abc_cost_scene_flip s)) =
       dist(abc_cost_scene_m s,abc_cost_scene_t s)`,
  REWRITE_TAC[ABC_COST_SCENE_DIST_MT; ABC_COST_SCENE_FLIP] THEN
  GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

let ABC_COST_SCENE_GAP = prove
 (`!a b. &0 < a
         ==> &0 <= sqrt(a pow 2 + b pow 2) - a /\
             sqrt(a pow 2 + b pow 2) - a <= b pow 2 / (&2 * a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a <= sqrt(a pow 2 + b pow 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RSQRT; REAL_LE_POW_2]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < a ==> &0 < &2 * a`] THEN
  ASM_SMT_TAC[SQRT_POW_2; REAL_LE_POW_2]);;

let ABC_COST_SCENE_AL = prove
 (`!s. &0 <= dist(abc_cost_scene_a s,abc_cost_scene_l s) - &1 /\
       dist(abc_cost_scene_a s,abc_cost_scene_l s) - &1 <=
       abc_cost_scene_height s pow 2 / &2`,
  ASM_SMT_TAC[ABC_COST_SCENE_DIST_AL; ABC_COST_SCENE_GAP]);;

let ABC_COST_SCENE_MT = prove
 (`!s. &0 <= dist(abc_cost_scene_m s,abc_cost_scene_t s) -
             abc_cost_scene_g s /\
       dist(abc_cost_scene_m s,abc_cost_scene_t s) - abc_cost_scene_g s <=
       abc_cost_scene_height s pow 2 / (&2 * abc_cost_scene_g s)`,
  ASM_SMT_TAC[ABC_COST_SCENE_DIST_MT; ABC_COST_SCENE_GAP; ABC_COST_SCENE_GONE]);;

let ABC_COST_SCENE_MT_PRIME = prove
 (`!s. (dist(abc_cost_scene_m s,abc_cost_scene_t s) - abc_cost_scene_g s) *
       abc_cost_scene_g s <= abc_cost_scene_height s pow 2 / &2`,
  ASM_SMT_TAC[ABC_COST_SCENE_MT; ABC_COST_SCENE_GONE; REAL_LE_RDIV_EQ]);;

let ABC_COST_SCENE_AM = prove
 (`!s. &2 + abc_cost_scene_height s pow 2 / &5 <=
       dist(abc_cost_scene_a s,abc_cost_scene_m s)`,
  GEN_TAC THEN REWRITE_TAC[ABC_COST_SCENE_DIST_AM] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN
  MP_TAC(SPEC_ALL ABC_COST_SCENE_TH) THEN
  SPEC_TAC(`abc_cost_scene_height s`,`h:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `h pow 2 <= &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&1 - h`; `&1 + h`] REAL_LE_MUL) THEN ANTS_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h pow 2`; `&1`; `h pow 2`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

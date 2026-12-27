(* ========================================================================= *)
(* The pairs of demands with a separating site, the separation of one pair   *)
(* of radii under an energy inequality (a convex duality argument), the      *)
(* openness of eligibility for lower semicontinuous profiles, and the        *)
(* finite menu of pairs that reaches a band around a radius and covers all   *)
(* pairs of radii.                                                           *)
(*                                                                           *)
(*   :beal_lm_h_pair                the tuples (site,left,right,height),     *)
(*                                  with the validity predicate              *)
(*                                  beal_lm_h_pair si sj sk z                *)
(*   beal_lm_h_pair_site z, _left z, _right z, _height z                     *)
(*                                  the components                           *)
(*   BEAL_LM_H_PAIR_TEMP_LEFT, _TEMP_RIGHT, _TEMP_LOWER                      *)
(*                                  the three conditions of validity         *)
(*   beal_lm_h_pair_reaches z r t   the sum of the two scores of z is below  *)
(*                                  r * (height - t)                         *)
(*   beal_lm_h_pair_vertical a b c  the low vertical site for tails          *)
(*   BEAL_LM_H_INTERSECTION         points x, y, z of the three sectors      *)
(*                                  with u * x + v * y = r * z               *)
(*   BEAL_LM_H_SEPARATE             separation for a single pair of radii    *)
(*   BEAL_LM_H_DEMAND_EVENTUAL      eligibility is open for a lower          *)
(*                                  semicontinuous profile                   *)
(*   BEAL_LM_H_LOW_ELIGIBLE         a demand (a - &1,b) with a at most the   *)
(*                                  floor of a radial profile is eligible    *)
(*                                  at u if &0 <= u and --u < b              *)
(*   BEAL_LM_H_FINITE_MENU          the finite menu                          *)
(*                                                                           *)
(* Encoding (as in Beal/beal_profile_product_localize.ml and                 *)
(* Beal/beal_profile_energy.ml).                                             *)
(* - A pair has data and three invariants that depend on the sectors: it is  *)
(*   a TUPLE with the validity predicate beal_lm_h_pair si sj sk z, whose    *)
(*   conjuncts are the invariants; the accessors are constants; a pair is    *)
(*   called z (as in Beal/beal_profile_product_binary.ml). A point x of a    *)
(*   sector is x IN beal_cone_sector_set si (the closed interval of its      *)
(*   slopes); the invariants are stated with                                 *)
(*   beal_cone_temp x (beal_lm_h_pair_site z).                               *)
(* - beal_lm_h_pair_vertical does not depend on the sectors (it has only     *)
(*   the arguments that the definition needs): beal_lm_h_pair_vertical a b c *)
(*   = (beal_cone_up a,(a,b),(a,c),a), a pair for all sectors                *)
(*   (BEAL_LM_H_PAIR_VERTICAL).                                              *)
(* - An existential over pairs (BEAL_LM_H_SEPARATE) or a set of pairs        *)
(*   (BEAL_LM_H_FINITE_MENU) carries the validity inside:                    *)
(*   ?z. beal_lm_h_pair si sj sk z /\ ..; the finite set of                  *)
(*   BEAL_LM_H_FINITE_MENU is M, with FINITE M and                           *)
(*   !z. z IN M ==> beal_lm_h_pair si sj sk z.                               *)
(* - Lower semicontinuity of f is written out as in                          *)
(*   Beal/beal_profile_raster_density.ml; for all x near u is                *)
(*   ?de. &0 < de /\ !x. abs (x - u) < de ==> .. (the point u included);     *)
(*   s is a neighbourhood of r is                                            *)
(*   ?de. &0 < de /\ !x. abs (x - r) < de ==> x IN s.                        *)
(* - The energy inequality is beal_prof_energy_le si sj sk f g h; a band is  *)
(*   beal_prof_is_band s.                                                    *)
(* Lemmas: BEAL_LM_H_PAIR_MK (the accessors at a tuple),                     *)
(* BEAL_LM_H_PAIR_VERTICAL (the vertical tuple is a pair, with its           *)
(* components), BEAL_LM_H_SEPARATION_SCALE, _SUM (a point of a scaled        *)
(* interval, of a sum of two scaled intervals), _MUL_NEAR (continuity of     *)
(* x |-> x * c in epsilon-delta form), _REACH_NEAR (a finite set of pairs    *)
(* that reach at r reaches near r).                                          *)
(* Proofs. BEAL_LM_H_INTERSECTION: sums and intersections of closed          *)
(* intervals (the three intervals are nonempty by BEAL_CONE_SECTOR_LT).      *)
(* BEAL_LM_H_SEPARATE: the duality argument (the tests at the sites          *)
(* beal_cone_up (&1), beal_cone_up (-- &1), the slope site and its           *)
(* negative, scaled by a natural number; REAL_ARCH).                         *)
(* BEAL_LM_H_DEMAND_EVENTUAL: continuity of a product in two steps.          *)
(* BEAL_LM_H_FINITE_MENU: compactness of a square (COMPACT_INTERVAL and the  *)
(* Heine-Borel property COMPACT_IMP_HEINE_BOREL of Multivariate/topology.ml  *)
(* on real^2), then the two vertical pairs for the tails.                    *)
(* Inputs: Beal/beal_profile_product_localize.ml (the demands) and           *)
(* Beal/beal_profile_energy.ml.                                              *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_product_localize.ml";;
needs "Beal/beal_profile_energy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pairs of demands with a separating site.                                  *)
(* ------------------------------------------------------------------------- *)

(* Pairs: the type of the tuples (site,left,right,height)                    *)
new_type_abbrev("beal_lm_h_pair",
 `:real^2#beal_lm_h_demand#beal_lm_h_demand#real`);;

let beal_lm_h_pair_site = new_definition
 `beal_lm_h_pair_site (z:beal_lm_h_pair) = FST z`;;

let beal_lm_h_pair_left = new_definition
 `beal_lm_h_pair_left (z:beal_lm_h_pair) = FST(SND z)`;;

let beal_lm_h_pair_right = new_definition
 `beal_lm_h_pair_right (z:beal_lm_h_pair) = FST(SND(SND z))`;;

let beal_lm_h_pair_height = new_definition
 `beal_lm_h_pair_height (z:beal_lm_h_pair) = SND(SND(SND z))`;;

(* the components of a tuple                                                 *)
let BEAL_LM_H_PAIR_MK = prove
 (`!(a:real^2) (l:beal_lm_h_demand) (r:beal_lm_h_demand) (h:real).
           beal_lm_h_pair_site (a,l,r,h) = a /\ beal_lm_h_pair_left (a,l,r,h) = l /\
           beal_lm_h_pair_right (a,l,r,h) = r /\ beal_lm_h_pair_height (a,l,r,h) = h`,
  REWRITE_TAC[beal_lm_h_pair_site; beal_lm_h_pair_left; beal_lm_h_pair_right;
            beal_lm_h_pair_height]);;

(* The validity of a pair: a simultaneous pair of demands, and separating    *)
(* site                                                                      *)
let beal_lm_h_pair = new_definition
 `beal_lm_h_pair (si:beal_sector) (sj:beal_sector) (sk:beal_sector)
                (z:beal_lm_h_pair) <=>
    (!x. x IN beal_cone_sector_set si
         ==> beal_cone_temp x (beal_lm_h_pair_site z) <=
             beal_lm_h_demand_height (beal_lm_h_pair_left z)) /\
    (!x. x IN beal_cone_sector_set sj
         ==> beal_cone_temp x (beal_lm_h_pair_site z) <=
             beal_lm_h_demand_height (beal_lm_h_pair_right z)) /\
    (!x. x IN beal_cone_sector_set sk
         ==> beal_lm_h_pair_height z <=
             beal_cone_temp x (beal_lm_h_pair_site z))`;;

let BEAL_LM_H_PAIR_TEMP_LEFT = prove
 (`!si sj sk z x.
           beal_lm_h_pair si sj sk z /\
           x IN beal_cone_sector_set si
           ==> beal_cone_temp x (beal_lm_h_pair_site z) <= beal_lm_h_demand_height
                 (beal_lm_h_pair_left z)`,
  SIMP_TAC[beal_lm_h_pair]);;

let BEAL_LM_H_PAIR_TEMP_RIGHT = prove
 (`!si sj sk z x.
           beal_lm_h_pair si sj sk z /\
           x IN beal_cone_sector_set sj
           ==> beal_cone_temp x (beal_lm_h_pair_site z) <= beal_lm_h_demand_height
                 (beal_lm_h_pair_right z)`,
  SIMP_TAC[beal_lm_h_pair]);;

let BEAL_LM_H_PAIR_TEMP_LOWER = prove
 (`!si sj sk z x.
           beal_lm_h_pair si sj sk z /\
           x IN beal_cone_sector_set sk
           ==> beal_lm_h_pair_height z <= beal_cone_temp x (beal_lm_h_pair_site z)`,
  SIMP_TAC[beal_lm_h_pair]);;

let beal_lm_h_pair_reaches = new_definition
 `beal_lm_h_pair_reaches (z:beal_lm_h_pair) (r:real) (t:real) <=>
    beal_lm_h_demand_score (beal_lm_h_pair_left z) +
    beal_lm_h_demand_score (beal_lm_h_pair_right z) <
    r * (beal_lm_h_pair_height z - t)`;;

(* ------------------------------------------------------------------------- *)
(* Separation for a single pair of radii.                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_SEPARATION_SCALE = prove
 (`!u c lo hi.
        &0 <= u /\ lo <= hi /\ u * lo <= c /\ c <= u * hi
        ==> ?x. lo <= x /\ x <= hi /\ u * x = c`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `u = &0` THENL
   [EXISTS_TAC `lo:real` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_DIV_LMUL]);;

let BEAL_LM_H_SEPARATION_SUM = prove
 (`!u v a1 a2 b1 b2 m.
        &0 <= u /\ &0 <= v /\ a1 <= a2 /\ b1 <= b2 /\
        u * a1 + v * b1 <= m /\ m <= u * a2 + v * b2
        ==> ?x y. a1 <= x /\ x <= a2 /\ b1 <= y /\ y <= b2 /\
                  u * x + v * y = m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m <= u * a2 + v * b1` THENL
   [MP_TAC(SPECL [`u:real`; `m - v * b1`; `a1:real`; `a2:real`]
      BEAL_LM_H_SEPARATION_SCALE) THEN
    ASM_SMT_TAC[];
    MP_TAC(SPECL [`v:real`; `m - u * a2`; `b1:real`; `b2:real`]
      BEAL_LM_H_SEPARATION_SCALE) THEN
    ASM_SMT_TAC[]]);;

let BEAL_LM_H_INTERSECTION = prove
 (`!si sj sk u v r.
           &0 <= u /\
           &0 <= v /\
           &0 <= r /\
           r * beal_cone_sector_lo sk <= u * beal_cone_sector_hi si + v * beal_cone_sector_hi sj /\
           u * beal_cone_sector_lo si + v * beal_cone_sector_lo sj <= r * beal_cone_sector_hi sk
           ==> ?x y z. x IN beal_cone_sector_set si /\ y IN beal_cone_sector_set sj /\ z IN
                 beal_cone_sector_set sk /\ u * x + v * y = r * z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_sector_set; IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[BEAL_CONE_SECTOR_LT; BEAL_LM_H_SEPARATION_SUM; BEAL_LM_H_SEPARATION_SCALE]);;

(* Separation for a single pair of radii                                     *)
let BEAL_LM_H_SEPARATE = prove
 (`!si sj sk f g h r t u v.
           beal_prof_energy_le si sj sk f g h /\
           &0 < r /\
           t < h r /\
           &0 <= u /\
           &0 <= v
           ==> ?z. beal_lm_h_pair si sj sk z /\ beal_lm_h_pair_reaches z r t /\
                 beal_lm_h_demand_eligible (beal_lm_h_pair_left z) f u /\ beal_lm_h_demand_eligible
                 (beal_lm_h_pair_right z) g v`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(S:real^2) c a b.
        (!x. x IN beal_cone_sector_set si ==> beal_cone_temp x S <= a) /\
        (!x. x IN beal_cone_sector_set sj ==> beal_cone_temp x S <= b) /\
        (!x. x IN beal_cone_sector_set sk ==> c <= beal_cone_temp x S)
        ==> r * (c - t) <= u * (a - f u) + v * (b - g v)`
  (LABEL_TAC "hfail") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    ABBREV_TAC `gap = r * (c - t) - (u * (a - f u) + v * (b - g v))` THEN
    EXISTS_TAC
     `((S:real^2),(a,u * (a - f u) + gap / &3),
       (b,v * (b - g v) + gap / &3),c):beal_lm_h_pair` THEN
    ASM_SMT_TAC[beal_lm_h_pair; beal_lm_h_pair_reaches; BEAL_LM_H_PAIR_MK;
      BEAL_LM_H_DEMAND_ELIGIBLE_PAIR; BEAL_LM_H_DEMAND_HEIGHT; BEAL_LM_H_DEMAND_SCORE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(S:real^2) c a b.
        (!x. x IN beal_cone_sector_set si ==> beal_cone_temp x S <= a) /\
        (!x. x IN beal_cone_sector_set sj ==> beal_cone_temp x S <= b) /\
        (!x. x IN beal_cone_sector_set sk ==> c <= beal_cone_temp x S)
        ==> r * c <= u * a + v * b`
  (LABEL_TAC "test") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `r * c - (u * a + v * b)` REAL_ARCH) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `r * t - u * f u - v * g v`) THEN
    USE_THEN "hfail" (MP_TAC o SPECL
     [`&n % (S:real^2)`; `&n * c`; `&n * a`; `&n * b`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[beal_cone_temp; VECTOR_MUL_COMPONENT] THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ARITH `(n * s1) * x + n * s2 = n * (s1 * x + s2)`] THEN
      ASM_SMT_TAC[beal_cone_temp; REAL_LE_LMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `u + v = r` ASSUME_TAC THENL
   [USE_THEN "test" (MP_TAC o SPECL [`beal_cone_up (&1)`; `&1`; `&1`; `&1`]) THEN
    USE_THEN "test" (MP_TAC o SPECL
     [`beal_cone_up (-- &1)`; `-- &1`; `-- &1`; `-- &1`]) THEN
    REWRITE_TAC[BEAL_CONE_TEMP_UP; REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "test" (MP_TAC o SPECL
   [`vector[&1; &0]:real^2`; `beal_cone_sector_lo sk`;
    `beal_cone_sector_hi si`; `beal_cone_sector_hi sj`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_cone_temp; VECTOR_2; beal_cone_sector_set; IN_REAL_INTERVAL];
    DISCH_TAC] THEN
  USE_THEN "test" (MP_TAC o SPECL
   [`--(vector[&1; &0]:real^2)`; `--(beal_cone_sector_hi sk)`;
    `--(beal_cone_sector_lo si)`; `--(beal_cone_sector_lo sj)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_cone_temp; VECTOR_NEG_COMPONENT; VECTOR_2; beal_cone_sector_set;
     IN_REAL_INTERVAL];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_H_INTERSECTION) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real`
    (X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`x:real`; `y:real`; `z:real`; `u:real`; `v:real`; `r:real`] o
    GEN_REWRITE_RULE I [beal_prof_energy_le]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "hfail" (MP_TAC o SPECL [`beal_cone_up (&0)`; `&0`; `&0`; `&0`]) THEN
  REWRITE_TAC[BEAL_CONE_TEMP_UP; REAL_LE_REFL] THEN
  SUBGOAL_THEN `r * t < r * h r` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_LMUL_EQ]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_LM_H_SEPARATION_MUL_NEAR = prove
 (`!c u e. &0 < e
           ==> ?d. &0 < d /\ !x. abs(x - u) < d ==> abs(x * c - u * c) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. x`; `c:real`; `atreal (u:real)`]
    REAL_CONTINUOUS_RMUL) THEN
  ASM_SMT_TAC[real_continuous_atreal]);;

let BEAL_LM_H_DEMAND_EVENTUAL = prove
 (`!(d:beal_lm_h_demand) f u.
           (!x y. y < f x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < f x') /\
           beal_lm_h_demand_eligible d f u
           ==> ?de. &0 < de /\ !x. abs (x - u) < de /\ &0 <= x ==> beal_lm_h_demand_eligible d f x`,
  REWRITE_TAC[beal_lm_h_demand_eligible] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `H = beal_lm_h_demand_height d` THEN
  ABBREV_TAC `sc = beal_lm_h_demand_score d` THEN
  SUBGOAL_THEN `?y. y < f(u:real) /\ u * (H - y) < sc`
   (X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC)
  THENL
   [MP_TAC(SPECL [`u:real`; `H - f(u:real)`; `sc - u * (H - f(u:real))`]
      BEAL_LM_H_SEPARATION_MUL_NEAR) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f(u:real) - e / &2` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real`; `y:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `de1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`H - y:real`; `u:real`; `sc - u * (H - y)`]
    BEAL_LM_H_SEPARATION_MUL_NEAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `de2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min de1 de2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LET_TRANS `x * (H - y)` THEN ASM_SMT_TAC[REAL_LE_LMUL]);;

(* Low vertical site for tails                                               *)
let beal_lm_h_pair_vertical = new_definition
 `beal_lm_h_pair_vertical (a:real) (b:real) (c:real) =
    ((beal_cone_up a,(a,b),(a,c),a):beal_lm_h_pair)`;;

(* the vertical tuple is a pair for all sectors, with its components         *)
let BEAL_LM_H_PAIR_VERTICAL = prove
 (`!si sj sk a b c.
           beal_lm_h_pair si sj sk (beal_lm_h_pair_vertical a b c) /\ beal_lm_h_pair_site
           (beal_lm_h_pair_vertical a b c) = beal_cone_up a /\ beal_lm_h_pair_left
           (beal_lm_h_pair_vertical a b c) = (a,b) /\ beal_lm_h_pair_right
           (beal_lm_h_pair_vertical a b c) = (a,c) /\ beal_lm_h_pair_height
           (beal_lm_h_pair_vertical a b c) = a`,
  REWRITE_TAC[beal_lm_h_pair; beal_lm_h_pair_vertical; beal_lm_h_pair_site;
            beal_lm_h_pair_left; beal_lm_h_pair_right; beal_lm_h_pair_height;
            beal_lm_h_demand_height; BEAL_CONE_TEMP_UP; REAL_LE_REFL]);;

let BEAL_LM_H_LOW_ELIGIBLE = prove
 (`!a b w f u.
           beal_prof_radial w f /\
           a <= w /\
           &0 <= u /\
           --u < b
           ==> beal_lm_h_demand_eligible (a - &1,b) f u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_LM_H_DEMAND_ELIGIBLE_PAIR] THEN
  ASM_CASES_TAC `u = &0` THENL
 [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `u * -- &1` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[BEAL_PROF_RADIAL_LE]);;

(* ------------------------------------------------------------------------- *)
(* The finite menu.                                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_H_SEPARATION_REACH_NEAR = prove
 (`!(M:beal_lm_h_pair->bool) r t.
        FINITE M /\ (!z. z IN M ==> beal_lm_h_pair_reaches z r t)
        ==> ?d. &0 < d /\
                !x. abs(x - r) < d
                    ==> !z. z IN M ==> beal_lm_h_pair_reaches z x t`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z0:beal_lm_h_pair`; `M:beal_lm_h_pair->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `beal_lm_h_pair_reaches z0 r t` THEN
  REWRITE_TAC[beal_lm_h_pair_reaches] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`beal_lm_h_pair_height z0 - t`; `r:real`;
    `r * (beal_lm_h_pair_height z0 - t) -
     (beal_lm_h_demand_score (beal_lm_h_pair_left z0) +
      beal_lm_h_demand_score (beal_lm_h_pair_right z0))`]
   BEAL_LM_H_SEPARATION_MUL_NEAR) THEN
  ASM_SMT_TAC[beal_lm_h_pair_reaches]);;

let BEAL_LM_H_FINITE_MENU = prove
 (`!si sj sk f g h u v r t.
           beal_prof_energy_le si sj sk f g h /\
           beal_prof_radial u f /\
           beal_prof_radial v g /\
           (!x y. y < f x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < f x') /\
           (!x y. y < g x ==> ?de. &0 < de /\ !x'. abs (x' - x) < de ==> y < g x') /\
           &0 < r /\
           t < h r
           ==> ?s M. beal_prof_is_band s /\ (?de. &0 < de /\ !x. abs (x - r) < de ==> x IN s) /\
                 FINITE M /\ (!z. z IN M ==> beal_lm_h_pair si sj sk z) /\
                 (!z x. z IN M /\ x IN s ==> beal_lm_h_pair_reaches z x t) /\
                 (!x y. &0 <= x /\ &0 <= y ==> ?z. z IN M /\ beal_lm_h_demand_eligible
                  (beal_lm_h_pair_left z) f x /\ beal_lm_h_demand_eligible (beal_lm_h_pair_right z)
                  g y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = min u v` THEN
  ABBREV_TAC `mm = abs(&1 - r * (a - &1 - t)) + &1` THEN
  MP_TAC(ISPEC `interval[vector[&0;&0]:real^2,vector[mm;mm]]`
    COMPACT_IMP_HEINE_BOREL) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\z:beal_lm_h_pair.
             interior {x:real^2 | &0 <= x$1 /\ &0 <= x$2
                  ==> beal_lm_h_demand_eligible (beal_lm_h_pair_left z) f (x$1) /\
                      beal_lm_h_demand_eligible (beal_lm_h_pair_right z) g (x$2)})
          {z | beal_lm_h_pair si sj sk z /\ beal_lm_h_pair_reaches z r t}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; OPEN_INTERIOR; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
      IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    X_GEN_TAC `x:real^2` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`si:beal_sector`; `sj:beal_sector`; `sk:beal_sector`;
                  `f:real->real`; `g:real->real`; `h:real->real`; `r:real`;
                  `t:real`; `(x:real^2)$1`; `(x:real^2)$2`]
          BEAL_LM_H_SEPARATE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `z:beal_lm_h_pair` THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTERIOR; SUBSET; IN_BALL;
      IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`beal_lm_h_pair_left z`; `f:real->real`; `(x:real^2)$1`]
          BEAL_LM_H_DEMAND_EVENTUAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`beal_lm_h_pair_right z`; `g:real->real`; `(x:real^2)$2`]
          BEAL_LM_H_DEMAND_EVENTUAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `y:real^2` THEN REWRITE_TAC[dist] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`x - y:real^2`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`x - y:real^2`; `2`] COMPONENT_LE_NORM) THEN
    ASM_SMT_TAC[VECTOR_SUB_COMPONENT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `F':(real^2->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\z:beal_lm_h_pair.
             interior {x:real^2 | &0 <= x$1 /\ &0 <= x$2
                  ==> beal_lm_h_demand_eligible (beal_lm_h_pair_left z) f (x$1) /\
                      beal_lm_h_demand_eligible (beal_lm_h_pair_right z) g (x$2)}`;
    `{z | beal_lm_h_pair si sj sk z /\ beal_lm_h_pair_reaches z r t}`;
    `F':(real^2->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D0:beal_lm_h_pair->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `!x y. &0 <= x /\ x <= mm /\ &0 <= y /\ y <= mm
          ==> ?z. z IN D0 /\
                  beal_lm_h_demand_eligible (beal_lm_h_pair_left z) f x /\
                  beal_lm_h_demand_eligible (beal_lm_h_pair_right z) g y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[x;y]:real^2` o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    ASM_SMT_TAC[INTERIOR_SUBSET; VECTOR_2];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = beal_lm_h_pair_vertical (a - &1) (--mm) (&1) INSERT
        beal_lm_h_pair_vertical (a - &1) (&1) (--mm) INSERT D0` THEN
  SUBGOAL_THEN `FINITE (M:beal_lm_h_pair->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN ASM_REWRITE_TAC[FINITE_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN M ==> beal_lm_h_pair si sj sk z /\ beal_lm_h_pair_reaches z r t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_H_PAIR_VERTICAL; beal_lm_h_pair_reaches;
     BEAL_LM_H_DEMAND_SCORE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_H_SEPARATION_REACH_NEAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d' = min d r` THEN
  MAP_EVERY EXISTS_TAC
   [`real_interval[r - d' / &2,r + d' / &2]`; `M:beal_lm_h_pair->bool`] THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_IS_BAND_ICC];
    EXISTS_TAC `d' / &2` THEN EXPAND_TAC "d'" THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `mm < x` THENL
     [ASM_SMT_TAC[BEAL_LM_H_PAIR_VERTICAL; BEAL_LM_H_LOW_ELIGIBLE];
      ALL_TAC] THEN
    ASM_CASES_TAC `mm < y` THENL
     [ASM_SMT_TAC[BEAL_LM_H_PAIR_VERTICAL; BEAL_LM_H_LOW_ELIGIBLE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`] o check (fun th ->
      can (find_term (fun t -> is_var t && fst(dest_var t) = "D0"))
          (concl th))) THEN
    ASM_SMT_TAC[]]);;

type_invention_error := false;;

(* ========================================================================= *)
(* Asymptotic quantities that are eps-close to a real constant               *)
(* (beal_asym_near), and families of asymptotic quantities indexed by a real *)
(* parameter that approach a finite limit (beal_asym_tracks).                *)
(*                                                                           *)
(*   beal_asym_near u x r eps      x is eps-close to the constant r          *)
(*     BEAL_ASYM_NEAR_LOWER, _NEAR_UPPER, _NEAR_DIFF, _NEAR_SMUL             *)
(*   beal_asym_tracks u f r        the family f approaches the limit r       *)
(*     BEAL_ASYM_TRACKS_DIFF, _TRACKS_SMUL, _TRACKS_LE, _TRACKS_EQ           *)
(*   BEAL_ASYM_NEAR_CONG, BEAL_ASYM_TRACKS_CONG                              *)
(*                                 the congruences for beal_asym_eq          *)
(*                                                                           *)
(* Encoding (Beal/beal_asymptotic.ml).                                       *)
(* - An asymptotic quantity is a representative x:I->real over the net       *)
(*   u:(I)net; a constant r is \i. r; x - y, |x| and the multiple of x by g  *)
(*   are taken at the indices (\i. x i - y i, \i. abs(x i), \i. g * x i);    *)
(*   <= is beal_asym_le and = is beal_asym_eq.                               *)
(* - beal_asym_near u x r eps, that is |x - r| <= eps, is                    *)
(*   beal_asym_le u (\i. abs(x i - r)) (\i. eps).                            *)
(* - A family indexed by a real parameter is f:real->I->real; the parameter  *)
(*   tends to infinity along at_posinfinity.                                 *)
(* - The hypothesis lib_ultrafilter u is omitted where the statement is      *)
(*   proved without it (it holds for every net): all statements except       *)
(*   BEAL_ASYM_TRACKS_LE and BEAL_ASYM_TRACKS_EQ, which need a proper        *)
(*   filter.                                                                 *)
(* Inputs: Beal/beal_asymptotic.ml (beal_asym_le, beal_asym_eq,              *)
(* BEAL_ASYM_LINARITH_TAC, BEAL_ASYM_LE_LMUL, BEAL_ASYM_CONST_LE).           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 13 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_asymptotic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* eps-close to a real constant.                                             *)
(* ------------------------------------------------------------------------- *)

let beal_asym_near = new_definition
 `beal_asym_near (u:(I)net) (x:I->real) (r:real) (eps:real) <=>
    beal_asym_le u (\i. abs(x i - r)) (\i. eps)`;;

(* Congruence of beal_asym_near for beal_asym_eq *)
let BEAL_ASYM_NEAR_CONG = prove
 (`!(u:(I)net) x x' r eps.
        beal_asym_eq u x x'
        ==> (beal_asym_near u x r eps <=> beal_asym_near u x' r eps)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_asym_near] THEN
  MATCH_MP_TAC BEAL_ASYM_LE_CONG THEN REWRITE_TAC[BEAL_ASYM_EQ_REFL] THEN
  BEAL_ASYM_LINARITH_TAC[ASSUME `beal_asym_eq (u:(I)net) x x'`]);;

let BEAL_ASYM_NEAR_LOWER = prove
 (`!(u:(I)net) x r eps.
        beal_asym_near u x r eps ==> beal_asym_le u (\i. r - eps) x`,
  REWRITE_TAC[beal_asym_near] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_NEAR_UPPER = prove
 (`!(u:(I)net) x r eps.
        beal_asym_near u x r eps ==> beal_asym_le u x (\i. r + eps)`,
  REWRITE_TAC[beal_asym_near] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_NEAR_DIFF = prove
 (`!(u:(I)net) x y b r s eps.
        beal_asym_near u (\i. x i - b i) r (eps / &2) /\
        beal_asym_near u (\i. y i - b i) s (eps / &2)
        ==> beal_asym_near u (\i. x i - y i) (r - s) eps`,
  REWRITE_TAC[beal_asym_near] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_ASYM_NEAR_SMUL = prove
 (`!(u:(I)net) x r eps g.
        &0 < g /\ beal_asym_near u x r (eps / g)
        ==> beal_asym_near u (\i. g * x i) (g * r) eps`,
  REWRITE_TAC[beal_asym_near] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `g:real`; `\i:I. abs(x i - r)`;
                 `\i:I. eps / g`] BEAL_ASYM_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL;
    REAL_ARITH `&0 < g ==> abs g = g`]);;

(* ------------------------------------------------------------------------- *)
(* Approaching a finite limit.                                               *)
(* ------------------------------------------------------------------------- *)

let beal_asym_tracks = new_definition
 `beal_asym_tracks (u:(I)net) (f:real->I->real) (r:real) <=>
    !eps. &0 < eps
          ==> eventually (\t. beal_asym_near u (f t) r eps) at_posinfinity`;;

(* Congruence of beal_asym_tracks for beal_asym_eq *)
let BEAL_ASYM_TRACKS_CONG = prove
 (`!(u:(I)net) (f:real->I->real) f' r.
        (!t. beal_asym_eq u (f t) (f' t))
        ==> (beal_asym_tracks u f r <=> beal_asym_tracks u f' r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_asym_tracks] THEN
  SUBGOAL_THEN
   `!t eps. beal_asym_near (u:(I)net) ((f:real->I->real) t) r eps <=>
            beal_asym_near u ((f':real->I->real) t) r eps`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[BEAL_ASYM_NEAR_CONG]);;

let BEAL_ASYM_TRACKS_DIFF = prove
 (`!(u:(I)net) f g c r s.
        beal_asym_tracks u (\t i. f t i - c t i) r /\
        beal_asym_tracks u (\t i. g t i - c t i) s
        ==> beal_asym_tracks u (\t i. f t i - g t i) (r - s)`,
  REWRITE_TAC[beal_asym_tracks] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `eps / &2`)) THEN
  ASM_REWRITE_TAC[REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP BEAL_ASYM_NEAR_DIFF));;

let BEAL_ASYM_TRACKS_SMUL = prove
 (`!(u:(I)net) f r a.
        beal_asym_tracks u f r /\ &0 < a
        ==> beal_asym_tracks u (\t i. a * f t i) (a * r)`,
  REWRITE_TAC[beal_asym_tracks] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `eps / a`) THEN
  ASM_SMT_TAC[REAL_LT_DIV; EVENTUALLY_MONO; BEAL_ASYM_NEAR_SMUL]);;

let BEAL_ASYM_TRACKS_LE = prove
 (`!(u:(I)net) f g r s.
        lib_ultrafilter u /\
        beal_asym_tracks u f r /\ beal_asym_tracks u g s /\
        (!t. beal_asym_le u (f t) (g t))
        ==> r <= s`,
  REWRITE_TAC[beal_asym_tracks] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "f")
    (CONJUNCTS_THEN2 (LABEL_TAC "g") ASSUME_TAC))) THEN
  MATCH_MP_TAC LIB_PF_LE_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (MP_TAC o SPEC `e / &2`)) ["g"; "f"] THEN
  ASM_REWRITE_TAC[REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; beal_asym_near] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `t:real`) THEN
  ASM_SIMP_TAC[GSYM BEAL_ASYM_CONST_LE] THEN BEAL_ASYM_ASM_ARITH_TAC[]);;

let BEAL_ASYM_TRACKS_EQ = prove
 (`!(u:(I)net) f g r s.
        lib_ultrafilter u /\
        beal_asym_tracks u f r /\ beal_asym_tracks u g s /\
        (!t. beal_asym_eq u (f t) (g t))
        ==> r = s`,
  ASM_SMT_TAC[BEAL_ASYM_TRACKS_LE; beal_asym_eq]);;

type_invention_error := false;;

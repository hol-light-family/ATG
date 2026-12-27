(* ========================================================================= *)
(* The residue theorem on a rectangle for finitely many simple poles.        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The boundary integral is the path integral over the positively         *)
(*    oriented rectangle rh_rectangle_path a b c d (corners a + ic, b + ic,  *)
(*    b + id, a + id), the path of the library theorems RECTANGLE_PATH and   *)
(*    WINDING_NUMBER_RECTANGLE. RH_RECTANGLE_RESIDUES states                 *)
(*      integral = 2 pi i * sum of residues                                  *)
(*    with the residue limits (s - z) f(s) --> r z at the poles z.           *)
(*  - The edge decomposition is RH_RECTANGLE_HAS_PATH_INTEGRAL_JOIN.         *)
(*  - The rectangle is given with a <= b and c <= d.                         *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/cauchy.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The positively oriented boundary of the rectangle [a,b] x [c,d].          *)
(* ------------------------------------------------------------------------- *)

let rh_rectangle_path = new_definition
 `rh_rectangle_path a b c d =
        linepath(Cx a + ii * Cx c,Cx b + ii * Cx c) ++
        linepath(Cx b + ii * Cx c,Cx b + ii * Cx d) ++
        linepath(Cx b + ii * Cx d,Cx a + ii * Cx d) ++
        linepath(Cx a + ii * Cx d,Cx a + ii * Cx c)`;;

let RH_RECTANGLE_PATH = prove
 (`!a b c d.
        a <= b /\ c <= d
        ==> valid_path(rh_rectangle_path a b c d) /\
            pathfinish(rh_rectangle_path a b c d) =
            pathstart(rh_rectangle_path a b c d) /\
            path_image(rh_rectangle_path a b c d) SUBSET
            interval[Cx a + ii * Cx c,Cx b + ii * Cx d] DIFF
            interval(Cx a + ii * Cx c,Cx b + ii * Cx d)`,
  REWRITE_TAC[rh_rectangle_path; RECTANGLE_PATH]);;

(* ------------------------------------------------------------------------- *)
(* A simple pole has a removable principal part.                             *)
(* ------------------------------------------------------------------------- *)

let RH_RECTANGLE_LOCAL_EXTENSION = prove
 (`!f p r u.
        open u /\ p IN u /\
        (!z. z IN u /\ ~(z = p) ==> f complex_differentiable at z) /\
        ((\s. (s - p) * f s) --> r) (at p)
        ==> ?l. ((\s. f s - r / (s - p)) --> l) (at p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. (f:complex->complex) s - r / (s - p)`; `p:complex`; `u:complex->bool`]
    HOLOMORPHIC_ON_EXTEND_LIM) THEN
  ASM_SIMP_TAC[INTERIOR_OPEN] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DELETE; GSYM complex_differentiable; IN_DELETE;
      COMPLEX_DIFFERENTIABLE_SUB;
      COMPLEX_DIFFERENTIABLE_DIV_AT; COMPLEX_SUB_0; COMPLEX_DIFFERENTIABLE_CONST;
      COMPLEX_DIFFERENTIABLE_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC `\s. (s - p) * (f:complex->complex) s - r` THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN CONV_TAC COMPLEX_FIELD;
      MP_TAC(ISPECL [`at (p:complex)`; `\s. (s - p) * (f:complex->complex) s`;
                     `\s:complex. (r:complex)`; `r:complex`; `r:complex`] LIM_SUB) THEN
      ASM_REWRITE_TAC[LIM_CONST; COMPLEX_SUB_REFL]];
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(g:complex->complex) p` THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN EXISTS_TAC `g:complex->complex` THEN
    ASM_SMT_TAC[OPEN_CONTAINS_BALL; IN_BALL; DIST_SYM; DIST_NZ; CONTINUOUS_AT;
      COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT]]);;

let RH_RECTANGLE_POLE_PART = prove
 (`!(r:complex->complex) S.
        FINITE S
        ==> (\w. vsum S (\z. r z / (w - z))) holomorphic_on ((:complex) DIFF S) /\
            open((:complex) DIFF S)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; IN_DIFF; IN_UNIV;
      COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[GSYM closed; FINITE_IMP_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* The residue theorem for finitely many simple poles.                       *)
(* ------------------------------------------------------------------------- *)

let RH_RECTANGLE_RESIDUES = prove
 (`!f r S a b c d.
        a <= b /\ c <= d /\ FINITE S /\
        (!z. z IN S ==> a < Re z /\ Re z < b /\ c < Im z /\ Im z < d) /\
        (!z. a <= Re z /\ Re z <= b /\ c <= Im z /\ Im z <= d /\ ~(z IN S)
             ==> f complex_differentiable at z) /\
        (!z. z IN S ==> ((\s. (s - z) * f s) --> r z) (at z))
        ==> (f has_path_integral (Cx(&2) * Cx pi * ii * vsum S r))
            (rh_rectangle_path a b c d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_rectangle_path] THEN
  MP_TAC(SPEC_ALL RECTANGLE_PATH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RECTANGLE_POLE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN S
        ==> ?l. ((\w. f w - vsum S (\z. r z / (w - z))) --> l) (at p)`
  MP_TAC THENL
   [X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `p:complex`; `(r:complex->complex) p`;
                   `interval(Cx a + ii * Cx c,Cx b + ii * Cx d) DIFF (S DELETE p)`]
       RH_RECTANGLE_LOCAL_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[OPEN_DIFF; OPEN_INTERVAL; FINITE_IMP_CLOSED; FINITE_DELETE;
                  IN_INTERVAL_CX_II];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `l:complex`) THEN
    EXISTS_TAC `l - vsum (S DELETE p) (\z. (r:complex->complex) z / (p - z))` THEN
    SUBGOAL_THEN
     `(\w. f w - vsum S (\z. (r:complex->complex) z / (w - z))) =
      (\w. (f w - r p / (w - p)) - vsum (S DELETE p) (\z. r z / (w - z)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:complex` THEN
      ASM_SIMP_TAC[VSUM_DELETE] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC LIM_SUB THEN ASM_SIMP_TAC[LIM_VSUM; FINITE_DELETE; IN_DELETE; LIM_COMPLEX_DIV;
      LIM_CONST; COMPLEX_SUB_0; LIM_SUB; LIM_AT_ID];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex->complex`) THEN
  ABBREV_TAC
   `G = \w. if w IN S then (l:complex->complex) w
            else f w - vsum S (\z. (r:complex->complex) z / (w - z))` THEN
  SUBGOAL_THEN
   `!w. ?e. &0 < e /\
            !x. dist(x,w) < e /\ ~(x = w) ==> ~((x:complex) IN S)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN
    MP_TAC(ISPEC `(:complex) DIFF (S DELETE w)` OPEN_CONTAINS_BALL) THEN
    ASM_SIMP_TAC[GSYM closed; FINITE_IMP_CLOSED; FINITE_DELETE] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
    ASM_SMT_TAC[IN_BALL; DIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ~(w IN S) /\
        (f:complex->complex) complex_differentiable at w
        ==> G complex_differentiable at w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC o SPEC `w:complex`) THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_TRANSFORM_AT THEN
    EXISTS_TAC `\w. f w - vsum S (\z. (r:complex->complex) z / (w - z))` THEN
    ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_SUB; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
  EXISTS_TAC `\w. (G:complex->complex) w + vsum S (\z. r z / (w - z))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((w:complex) IN S)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_INTERVAL_CX_II];
      EXPAND_TAC "G" THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * vsum S r =
    Cx(&0) + vsum S (\z. Cx(&2) * Cx pi * ii * (r:complex->complex) z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ADD_LID; VSUM_COMPLEX_LMUL]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CAUCHY_THEOREM_CONVEX THEN
    MAP_EVERY EXISTS_TAC
     [`interval[Cx a + ii * Cx c,Cx b + ii * Cx d]`; `S:complex->bool`] THEN
    ASM_REWRITE_TAC[CONVEX_INTERVAL; INTERIOR_CLOSED_INTERVAL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_INTERVAL_CX_II] THEN
      STRIP_TAC THEN ASM_CASES_TAC `(w:complex) IN S` THENL
       [REWRITE_TAC[CONTINUOUS_AT] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC o SPEC `w:complex`) THEN
        ASM_SMT_TAC[LIM_TRANSFORM_AT];
        ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT]];
      ASM_SMT_TAC[IN_INTERVAL_CX_II];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:complex` o check (fun th ->
        can (find_term ((=) `Im`)) (concl th) && is_imp (snd(strip_forall(concl th))) &&
        not (can (find_term ((=) `(complex_differentiable)`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s:complex. (r:complex->complex) p`;
    `interval[Cx a + ii * Cx c,Cx b + ii * Cx d]`;
    `{}:complex->bool`;
    `linepath(Cx a + ii * Cx c,Cx b + ii * Cx c) ++
     linepath(Cx b + ii * Cx c,Cx b + ii * Cx d) ++
     linepath(Cx b + ii * Cx d,Cx a + ii * Cx d) ++
     linepath(Cx a + ii * Cx d,Cx a + ii * Cx c)`;
    `p:complex`] CAUCHY_INTEGRAL_FORMULA_CONVEX) THEN
  ASM_SIMP_TAC[CONVEX_INTERVAL; FINITE_EMPTY; INTERIOR_CLOSED_INTERVAL; CONTINUOUS_ON_CONST;
               COMPLEX_DIFFERENTIABLE_CONST; IN_INTERVAL_CX_II] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_INTERVAL_CX_II]; ALL_TAC] THEN
  ASM_SMT_TAC[WINDING_NUMBER_RECTANGLE; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Splitting the rectangle integral into the four edges.                     *)
(* ------------------------------------------------------------------------- *)

let RH_RECTANGLE_HAS_PATH_INTEGRAL_JOIN = prove
 (`!f i1 i2 i3 i4 a b c d.
        (f has_path_integral i1) (linepath(Cx a + ii * Cx c,Cx b + ii * Cx c)) /\
        (f has_path_integral i2) (linepath(Cx b + ii * Cx c,Cx b + ii * Cx d)) /\
        (f has_path_integral i3) (linepath(Cx b + ii * Cx d,Cx a + ii * Cx d)) /\
        (f has_path_integral i4) (linepath(Cx a + ii * Cx d,Cx a + ii * Cx c))
        ==> (f has_path_integral (i1 + i2 + i3 + i4))
            (rh_rectangle_path a b c d)`,
  ASM_SIMP_TAC[rh_rectangle_path; HAS_PATH_INTEGRAL_JOIN; VALID_PATH_LINEPATH; VALID_PATH_JOIN;
    PATHSTART_LINEPATH; PATHFINISH_LINEPATH; PATHSTART_JOIN]);;

(* ========================================================================= *)
(* Horizontal sensor profiles: lines, two-clause tents (an increasing and a  *)
(* decreasing branch, each a finite maximum of lines, and their minimum, the *)
(* profile W), the operations straight, damp and lower, and finite families  *)
(* of sensors (tents applied to signals).                                    *)
(*                                                                           *)
(* Lines. A line with slope a and intercept b is the pair (a,b):real#real;   *)
(* the slope and the intercept of l are FST l and SND l, and the value of l  *)
(* at x is rh_activation_line_eval l x = FST l times x plus SND l.           *)
(*                                                                           *)
(* Tents. The index sets I (nonempty) and J of a tent are finite sets of the *)
(* universal index type idx of Tensor/tr_basic.ml, so that the files that    *)
(* use tents can build them over products, options and subsets of index sets *)
(* (ixprod, ixoption, ...) and families of tents with different index sets   *)
(* have one type. A tent is a record of type rh_activation_tent, built by    *)
(* rh_activation_tent_mk from I, J, head (a function idx -> line, relevant   *)
(* on I), row and side (relevant on J); the accessors are                    *)
(* rh_activation_tent_i, _j, _head, _row, _side. The predicate               *)
(* rh_activation_tent t says that t is a valid tent: I finite and nonempty,  *)
(* J finite, and six conditions on the slopes and intercepts of the head,    *)
(* row and side lines. The lines of the decreasing branch are indexed by the *)
(* set ixoption J: rh_activation_tent_branch t is the row at ixnone and the  *)
(* side line j at ixsome j. The branches f and g (rh_activation_tent_f,      *)
(* rh_activation_tent_g) are sup of finite images, and the profile W         *)
(* (rh_activation_tent_w) is min f g.                                        *)
(*                                                                           *)
(* Sensors. A family of sensors (an index set, tents, signals z:idx->L->R)   *)
(* is a record of type (L,R)rh_activation_sensors with index set a finite    *)
(* set of idx; append (rh_activation_sensors_append S T) uses the disjoint   *)
(* sum ixsum of Tensor/tr_basic.ml with the case split                       *)
(* rh_activation_sensors_elim. The predicate rh_activation_sensors S says    *)
(* that the index set is finite and every tent on it is valid. That S has    *)
(* the tent t on the signal z is rh_activation_sensors_has S z t.            *)
(* RH_ACTIVATION_SENSORS_SUM_APPEND is stated for real sums.                 *)
(*                                                                           *)
(* Validity. rh_activation_tent_straight u v is a valid tent under the       *)
(* hypotheses of RH_ACTIVATION_TENT_STRAIGHT; the validity of damp, lower,   *)
(* append and lower of sensors are theorems (RH_ACTIVATION_TENT_DAMP,        *)
(* RH_ACTIVATION_TENT_LOWER, RH_ACTIVATION_SENSORS_APPEND,                   *)
(* RH_ACTIVATION_SENSORS_LOWER). Lemmas on tents assume rh_activation_tent t *)
(* and membership of the indices in the index sets. Continuity is            *)
(* real_continuous at every point. The equality                              *)
(* RH_ACTIVATION_SENSORS_LOWER_APPEND holds exactly, without validity        *)
(* hypotheses. The empty family is rh_activation_sensors_empty; the damping  *)
(* of a family is rh_activation_sensors_damp.                                *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 81 of the 89 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
needs "Tensor/tr_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lines.                                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_activation_line_eval = new_definition
 `rh_activation_line_eval (l:real#real) (x:real) = FST l * x + SND l`;;

let rh_activation_line_lower = new_definition
 `rh_activation_line_lower (l:real#real) (r:real) = (FST l,SND l - r)`;;

let RH_ACTIVATION_LINE_APPLY = prove
 (`!l x. rh_activation_line_eval l x = FST l * x + SND l`,
  REWRITE_TAC[rh_activation_line_eval]);;

let RH_ACTIVATION_LINE_APPLY_ZERO = prove
 (`!l. rh_activation_line_eval l (&0) = SND l`,
  REWRITE_TAC[rh_activation_line_eval] THEN REAL_ARITH_TAC);;

let RH_ACTIVATION_LINE_CONTINUOUS = prove
 (`!l x. (rh_activation_line_eval l) real_continuous atreal x`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `rh_activation_line_eval l = (\x. FST l * x + SND l)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; rh_activation_line_eval]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN REWRITE_TAC[REAL_CONTINUOUS_AT_ID]);;

let RH_ACTIVATION_LINE_MONO = prove
 (`!l x y. &0 <= FST l /\ x <= y
           ==> rh_activation_line_eval l x <= rh_activation_line_eval l y`,
  ASM_SMT_TAC[rh_activation_line_eval; REAL_LE_LMUL]);;

let RH_ACTIVATION_LINE_ANTI = prove
 (`!l x y. FST l <= &0 /\ x <= y
           ==> rh_activation_line_eval l y <= rh_activation_line_eval l x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_activation_line_eval] THEN
  MP_TAC(SPECL [`--FST(l:real#real)`; `x:real`; `y:real`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let RH_ACTIVATION_LINE_LOWER = prove
 (`(!l r. FST(rh_activation_line_lower l r) = FST l) /\
   (!l r. SND(rh_activation_line_lower l r) = SND l - r)`,
  REWRITE_TAC[rh_activation_line_lower]);;

let RH_ACTIVATION_LINE_LOWER_APPLY = prove
 (`!l r x. rh_activation_line_eval (rh_activation_line_lower l r) x =
           rh_activation_line_eval l x - r`,
  REWRITE_TAC[rh_activation_line_eval; rh_activation_line_lower] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tents: the record and its validity.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_activation_tent_INDUCT,rh_activation_tent_RECURSION = define_type
 "rh_activation_tent =
    rh_activation_tent_mk (idx->bool) (idx->bool) (idx->real#real)
                          (real#real) (idx->real#real)";;

let rh_activation_tent_i = define
 `rh_activation_tent_i (rh_activation_tent_mk ix jx hd rw sd) = ix`;;

let rh_activation_tent_j = define
 `rh_activation_tent_j (rh_activation_tent_mk ix jx hd rw sd) = jx`;;

let rh_activation_tent_head = define
 `rh_activation_tent_head (rh_activation_tent_mk ix jx hd rw sd) = hd`;;

let rh_activation_tent_row = define
 `rh_activation_tent_row (rh_activation_tent_mk ix jx hd rw sd) = rw`;;

let rh_activation_tent_side = define
 `rh_activation_tent_side (rh_activation_tent_mk ix jx hd rw sd) = sd`;;

let rh_activation_tent = new_definition
 `rh_activation_tent (t:rh_activation_tent) <=>
        FINITE (rh_activation_tent_i t) /\ ~(rh_activation_tent_i t = {}) /\
        FINITE (rh_activation_tent_j t) /\
        (!i. i IN rh_activation_tent_i t
             ==> &0 < FST(rh_activation_tent_head t i)) /\
        FST(rh_activation_tent_row t) < &0 /\
        (!j. j IN rh_activation_tent_j t
             ==> FST(rh_activation_tent_side t j) < &0) /\
        (!i. i IN rh_activation_tent_i t
             ==> SND(rh_activation_tent_head t i) < &0) /\
        (!i. i IN rh_activation_tent_i t
             ==> SND(rh_activation_tent_head t i) <
                 SND(rh_activation_tent_row t)) /\
        (!j. j IN rh_activation_tent_j t
             ==> SND(rh_activation_tent_side t j) <
                 SND(rh_activation_tent_row t))`;;

(* ------------------------------------------------------------------------- *)
(* Branches and the profile.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_activation_tent_f = new_definition
 `rh_activation_tent_f (t:rh_activation_tent) (x:real) =
        sup (IMAGE (\i. rh_activation_line_eval (rh_activation_tent_head t i) x)
                   (rh_activation_tent_i t))`;;

let rh_activation_tent_branch = new_definition
 `rh_activation_tent_branch (t:rh_activation_tent) (oj:idx) =
        if oj = ixnone then rh_activation_tent_row t
        else rh_activation_tent_side t (@j. oj = ixsome j)`;;

let rh_activation_tent_g = new_definition
 `rh_activation_tent_g (t:rh_activation_tent) (x:real) =
        sup (IMAGE (\oj. rh_activation_line_eval
                           (rh_activation_tent_branch t oj) x)
                   (ixoption (rh_activation_tent_j t)))`;;

let rh_activation_tent_w = new_definition
 `rh_activation_tent_w (t:rh_activation_tent) (x:real) =
        min (rh_activation_tent_f t x) (rh_activation_tent_g t x)`;;

let RH_ACTIVATION_SUP_IMAGE = prove
 (`!(h:A->real) s.
        FINITE s /\ ~(s = {})
        ==> (!i. i IN s ==> h i <= sup (IMAGE h s)) /\
            (?i. i IN s /\ sup (IMAGE h s) = h i) /\
            (!y. sup (IMAGE h s) <= y <=> !i. i IN s ==> h i <= y) /\
            (!y. sup (IMAGE h s) < y <=> !i. i IN s ==> h i < y)`,
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; REAL_SUP_LE_FINITE; REAL_SUP_LT_FINITE;
    SUP_FINITE; IN_IMAGE]);;

let RH_ACTIVATION_SUP_IMAGE_CONTINUOUS = prove
 (`!(h:A->real->real) s x0.
        FINITE s /\ ~(s = {}) /\
        (!i. i IN s ==> (h i) real_continuous atreal x0)
        ==> (\x. sup (IMAGE (\i. h i x) s)) real_continuous atreal x0`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `x0:real` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IMAGE_CLAUSES; SUP_INSERT_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ASM_SMT_TAC[REAL_CONTINUOUS_MAX; ETA_AX]);;

let RH_ACTIVATION_SUP_IMAGE_SUB = prove
 (`!(h:A->real) s c.
        FINITE s /\ ~(s = {})
        ==> sup (IMAGE (\i. h i - c) s) = sup (IMAGE h s) - c`,
  ASM_SMT_TAC[RH_ACTIVATION_SUP_IMAGE]);;

let RH_ACTIVATION_TENT_BRANCH = prove
 (`(!t. rh_activation_tent_branch t ixnone = rh_activation_tent_row t) /\
   (!t j. rh_activation_tent_branch t (ixsome j) =
          rh_activation_tent_side t j)`,
  ASM_SMT_TAC[rh_activation_tent_branch; TR_BASIC_IXOPTION_INJ]);;

let RH_ACTIVATION_TENT_FIN = prove
 (`!t. rh_activation_tent t
       ==> FINITE (rh_activation_tent_i t) /\ ~(rh_activation_tent_i t = {}) /\
           FINITE (ixoption (rh_activation_tent_j t)) /\
           ~(ixoption (rh_activation_tent_j t) = {})`,
  SIMP_TAC[rh_activation_tent; TR_BASIC_FINITE_IXOPTION; ixoption;
           NOT_INSERT_EMPTY]);;

let RH_ACTIVATION_TENT_FORALL_OPTION = prove
 (`!t P. (!oj. oj IN ixoption (rh_activation_tent_j t)
               ==> P (rh_activation_tent_branch t oj)) <=>
         P (rh_activation_tent_row t) /\
         (!j. j IN rh_activation_tent_j t ==> P (rh_activation_tent_side t j))`,
  REWRITE_TAC[ixoption; FORALL_IN_INSERT; FORALL_IN_IMAGE;
              RH_ACTIVATION_TENT_BRANCH]);;

let RH_ACTIVATION_TENT_F_SUP = prove
 (`!t x. rh_activation_tent t
         ==> (!i. i IN rh_activation_tent_i t
                  ==> rh_activation_line_eval (rh_activation_tent_head t i) x <=
                      rh_activation_tent_f t x) /\
             (!y. rh_activation_tent_f t x <= y <=>
                  !i. i IN rh_activation_tent_i t
                      ==> rh_activation_line_eval (rh_activation_tent_head t i) x
                          <= y) /\
             (!y. rh_activation_tent_f t x < y <=>
                  !i. i IN rh_activation_tent_i t
                      ==> rh_activation_line_eval (rh_activation_tent_head t i) x
                          < y)`,
  ASM_SMT_TAC[rh_activation_tent_f; RH_ACTIVATION_SUP_IMAGE;
    RH_ACTIVATION_TENT_FIN]);;

let RH_ACTIVATION_TENT_G_SUP = prove
 (`!t x. rh_activation_tent t
         ==> rh_activation_line_eval (rh_activation_tent_row t) x <=
             rh_activation_tent_g t x /\
             (!j. j IN rh_activation_tent_j t
                  ==> rh_activation_line_eval (rh_activation_tent_side t j) x <=
                      rh_activation_tent_g t x) /\
             (!y. rh_activation_tent_g t x <= y <=>
                  rh_activation_line_eval (rh_activation_tent_row t) x <= y /\
                  !j. j IN rh_activation_tent_j t
                      ==> rh_activation_line_eval (rh_activation_tent_side t j) x
                          <= y) /\
             (!y. rh_activation_tent_g t x < y <=>
                  rh_activation_line_eval (rh_activation_tent_row t) x < y /\
                  !j. j IN rh_activation_tent_j t
                      ==> rh_activation_line_eval (rh_activation_tent_side t j) x
                          < y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_activation_tent_g] THEN
  MP_TAC(ISPECL [`\oj. rh_activation_line_eval (rh_activation_tent_branch t oj) x`;
                 `ixoption (rh_activation_tent_j t)`] RH_ACTIVATION_SUP_IMAGE) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_FIN] THEN
  REWRITE_TAC[RH_ACTIVATION_TENT_FORALL_OPTION
    (* P instantiated by higher-order matching *)] THEN
  SIMP_TAC[]);;

let RH_ACTIVATION_TENT_HEAD_LE = prove
 (`!t x i. rh_activation_tent t /\ i IN rh_activation_tent_i t
           ==> rh_activation_line_eval (rh_activation_tent_head t i) x <=
               rh_activation_tent_f t x`,
  MESON_TAC[RH_ACTIVATION_TENT_F_SUP]);;

let RH_ACTIVATION_TENT_ROW_LE = prove
 (`!t x. rh_activation_tent t
         ==> rh_activation_line_eval (rh_activation_tent_row t) x <=
             rh_activation_tent_g t x`,
  SMT_TAC[RH_ACTIVATION_TENT_G_SUP]);;

let RH_ACTIVATION_TENT_SIDE_LE = prove
 (`!t x j. rh_activation_tent t /\ j IN rh_activation_tent_j t
           ==> rh_activation_line_eval (rh_activation_tent_side t j) x <=
               rh_activation_tent_g t x`,
  SMT_TAC[RH_ACTIVATION_TENT_G_SUP]);;

let RH_ACTIVATION_TENT_F_LE = prove
 (`!t x y. rh_activation_tent t
           ==> (rh_activation_tent_f t x <= y <=>
                !i. i IN rh_activation_tent_i t
                    ==> rh_activation_line_eval (rh_activation_tent_head t i) x
                        <= y)`,
  SIMP_TAC[RH_ACTIVATION_TENT_F_SUP]);;

let RH_ACTIVATION_TENT_F_LT = prove
 (`!t x y. rh_activation_tent t
           ==> (rh_activation_tent_f t x < y <=>
                !i. i IN rh_activation_tent_i t
                    ==> rh_activation_line_eval (rh_activation_tent_head t i) x
                        < y)`,
  SIMP_TAC[RH_ACTIVATION_TENT_F_SUP]);;

let RH_ACTIVATION_TENT_G_LE = prove
 (`!t x y. rh_activation_tent t
           ==> (rh_activation_tent_g t x <= y <=>
                rh_activation_line_eval (rh_activation_tent_row t) x <= y /\
                !j. j IN rh_activation_tent_j t
                    ==> rh_activation_line_eval (rh_activation_tent_side t j) x
                        <= y)`,
  SIMP_TAC[RH_ACTIVATION_TENT_G_SUP]);;

let RH_ACTIVATION_TENT_CONTINUOUS_F = prove
 (`!t x. rh_activation_tent t
         ==> (rh_activation_tent_f t) real_continuous atreal x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_activation_tent_f] THEN
  MATCH_MP_TAC RH_ACTIVATION_SUP_IMAGE_CONTINUOUS THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_FIN; RH_ACTIVATION_LINE_CONTINUOUS; ETA_AX]);;

let RH_ACTIVATION_TENT_CONTINUOUS_G = prove
 (`!t x. rh_activation_tent t
         ==> (rh_activation_tent_g t) real_continuous atreal x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_activation_tent_g] THEN
  MATCH_MP_TAC RH_ACTIVATION_SUP_IMAGE_CONTINUOUS THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_FIN; RH_ACTIVATION_LINE_CONTINUOUS; ETA_AX]);;

let RH_ACTIVATION_TENT_CONTINUOUS_W = prove
 (`!t x. rh_activation_tent t
         ==> (rh_activation_tent_w t) real_continuous atreal x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_activation_tent_w] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_MIN THEN ASM_SIMP_TAC[ETA_AX;
    RH_ACTIVATION_TENT_CONTINUOUS_F; RH_ACTIVATION_TENT_CONTINUOUS_G]);;

let RH_ACTIVATION_TENT_F_MONO = prove
 (`!t x y. rh_activation_tent t /\ x <= y
           ==> rh_activation_tent_f t x <= rh_activation_tent_f t y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_ACTIVATION_TENT_F_LE] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  ASM_SMT_TAC[RH_ACTIVATION_TENT_HEAD_LE; RH_ACTIVATION_LINE_MONO;
    rh_activation_tent]);;

let RH_ACTIVATION_TENT_G_ANTI = prove
 (`!t x y. rh_activation_tent t /\ x <= y
           ==> rh_activation_tent_g t y <= rh_activation_tent_g t x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_ACTIVATION_TENT_G_LE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    ASM_SMT_TAC[RH_ACTIVATION_TENT_ROW_LE; RH_ACTIVATION_LINE_ANTI;
      rh_activation_tent];
    ASM_SMT_TAC[RH_ACTIVATION_TENT_SIDE_LE; RH_ACTIVATION_LINE_ANTI;
      rh_activation_tent]]);;

let RH_ACTIVATION_TENT_F_NEG = prove
 (`!t. rh_activation_tent t ==> rh_activation_tent_f t (&0) < &0`,
  SIMP_TAC[RH_ACTIVATION_TENT_F_LT; RH_ACTIVATION_LINE_APPLY_ZERO;
    rh_activation_tent]);;

let RH_ACTIVATION_TENT_F_LT_ROW = prove
 (`!t. rh_activation_tent t
       ==> rh_activation_tent_f t (&0) < SND(rh_activation_tent_row t)`,
  SIMP_TAC[RH_ACTIVATION_TENT_F_LT; RH_ACTIVATION_LINE_APPLY_ZERO;
    rh_activation_tent]);;

let RH_ACTIVATION_TENT_G_ZERO = prove
 (`!t. rh_activation_tent t
       ==> rh_activation_tent_g t (&0) = SND(rh_activation_tent_row t)`,
  ASM_SMT_TAC[RH_ACTIVATION_TENT_G_LE;
    RH_ACTIVATION_LINE_APPLY_ZERO; rh_activation_tent]);;

(* ------------------------------------------------------------------------- *)
(* Valid cuts and the global bound.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_activation_tent_valid_cut = new_definition
 `rh_activation_tent_valid_cut (t:rh_activation_tent) (d:real) <=>
        &0 < d /\ rh_activation_tent_f t d <= &0 /\
        rh_activation_tent_f t d <= rh_activation_tent_g t d`;;

let RH_ACTIVATION_TENT_EXISTS_VALID_CUT = prove
 (`!t. rh_activation_tent t ==> ?d. rh_activation_tent_valid_cut t d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_activation_tent_valid_cut] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_TENT_F_NEG) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_TENT_F_LT_ROW) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_TENT_G_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `e = min (--(rh_activation_tent_f t (&0)))
                      (rh_activation_tent_g t (&0) - rh_activation_tent_f t (&0))
                  / &2` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t:rh_activation_tent`; `&0`] RH_ACTIVATION_TENT_CONTINUOUS_F) THEN
  MP_TAC(SPECL [`t:rh_activation_tent`; `&0`] RH_ACTIVATION_TENT_CONTINUOUS_G) THEN
  ASM_REWRITE_TAC[real_continuous_atreal] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d2 / &2` THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_TENT_W_LE = prove
 (`!t x. rh_activation_tent t
         ==> rh_activation_tent_w t x <= SND(rh_activation_tent_row t)`,
  ASM_SMT_TAC[rh_activation_tent_w; RH_ACTIVATION_TENT_G_ZERO;
    RH_ACTIVATION_TENT_G_ANTI; RH_ACTIVATION_TENT_F_MONO;
    RH_ACTIVATION_TENT_F_LT_ROW]);;

let RH_ACTIVATION_TENT_VALID_CUT_NONPOS = prove
 (`!t d x. rh_activation_tent t /\ rh_activation_tent_valid_cut t d /\ x <= d
           ==> rh_activation_tent_w t x <= &0`,
  ASM_SMT_TAC[rh_activation_tent_valid_cut; rh_activation_tent_w;
    RH_ACTIVATION_TENT_F_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Two straight lines as a tent.                                             *)
(* ------------------------------------------------------------------------- *)

let rh_activation_tent_straight = new_definition
 `rh_activation_tent_straight (u:real#real) (v:real#real) =
        rh_activation_tent_mk {ixunit} {} (\i. u) v (\j. v)`;;

let RH_ACTIVATION_TENT_STRAIGHT = prove
 (`!u v. &0 < FST u /\ FST v < &0 /\ SND u < &0 /\ SND u < SND v
         ==> rh_activation_tent (rh_activation_tent_straight u v)`,
  ASM_SMT_TAC[rh_activation_tent; rh_activation_tent_straight;
    rh_activation_tent_i; rh_activation_tent_j; rh_activation_tent_head;
    rh_activation_tent_row; rh_activation_tent_side; FINITE_SING; FINITE_EMPTY;
    NOT_INSERT_EMPTY; IN_SING; NOT_IN_EMPTY]);;

let RH_ACTIVATION_TENT_F_STRAIGHT = prove
 (`!u v x. rh_activation_tent_f (rh_activation_tent_straight u v) x =
           rh_activation_line_eval u x`,
  REWRITE_TAC[rh_activation_tent_f; rh_activation_tent_straight;
              rh_activation_tent_i; rh_activation_tent_head; IMAGE_CLAUSES;
              SUP_SING]);;

let RH_ACTIVATION_TENT_G_STRAIGHT = prove
 (`!u v x. rh_activation_tent_g (rh_activation_tent_straight u v) x =
           rh_activation_line_eval v x`,
  REWRITE_TAC[rh_activation_tent_g; rh_activation_tent_straight;
              rh_activation_tent_j; ixoption; IMAGE_CLAUSES; SUP_SING;
              RH_ACTIVATION_TENT_BRANCH; rh_activation_tent_row]);;

(* ------------------------------------------------------------------------- *)
(* Damping and lowering.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_activation_tent_damp = new_definition
 `rh_activation_tent_damp (t:rh_activation_tent) (r:real) (p:real) (q:real) =
        rh_activation_tent_mk (rh_activation_tent_i t) (rh_activation_tent_j t)
          (\i. rh_activation_line_lower (rh_activation_tent_head t i)
                 (max r (&0) + max p (&0)))
          (rh_activation_line_lower (rh_activation_tent_row t) (max r (&0)))
          (\j. rh_activation_line_lower (rh_activation_tent_side t j)
                 (max r (&0) + max q (&0)))`;;

let rh_activation_tent_lower = new_definition
 `rh_activation_tent_lower (t:rh_activation_tent) (r:real) =
        rh_activation_tent_mk (rh_activation_tent_i t) (rh_activation_tent_j t)
          (\i. rh_activation_line_lower (rh_activation_tent_head t i)
                 (max r (&0)))
          (rh_activation_line_lower (rh_activation_tent_row t) (max r (&0)))
          (\j. rh_activation_line_lower (rh_activation_tent_side t j)
                 (max r (&0)))`;;

let RH_ACTIVATION_TENT_DAMP = prove
 (`!t r p q. rh_activation_tent t
             ==> rh_activation_tent (rh_activation_tent_damp t r p q)`,
  ASM_SMT_TAC[rh_activation_tent; rh_activation_tent_damp; rh_activation_tent_i;
    rh_activation_tent_j; rh_activation_tent_head; rh_activation_tent_row;
    rh_activation_tent_side; RH_ACTIVATION_LINE_LOWER]);;

let RH_ACTIVATION_TENT_LOWER = prove
 (`!t r. rh_activation_tent t
         ==> rh_activation_tent (rh_activation_tent_lower t r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_tent; rh_activation_tent_lower;
              rh_activation_tent_i; rh_activation_tent_j;
              rh_activation_tent_head; rh_activation_tent_row;
              rh_activation_tent_side; RH_ACTIVATION_LINE_LOWER] THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_TENT_F_LOWER = prove
 (`!t r x. rh_activation_tent t
           ==> rh_activation_tent_f (rh_activation_tent_lower t r) x =
               rh_activation_tent_f t x - max r (&0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_activation_tent_f; rh_activation_tent_lower;
              rh_activation_tent_i; rh_activation_tent_head;
              RH_ACTIVATION_LINE_LOWER_APPLY] THEN
  ASM_SMT_TAC[RH_ACTIVATION_SUP_IMAGE_SUB; RH_ACTIVATION_TENT_FIN]);;

let RH_ACTIVATION_TENT_BRANCH_LOWER = prove
 (`!t r oj. rh_activation_tent_branch (rh_activation_tent_lower t r) oj =
            rh_activation_line_lower (rh_activation_tent_branch t oj)
                                     (max r (&0))`,
  ASM_SMT_TAC[rh_activation_tent_branch; rh_activation_tent_lower;
    rh_activation_tent_row; rh_activation_tent_side]);;

let RH_ACTIVATION_TENT_G_LOWER = prove
 (`!t r x. rh_activation_tent t
           ==> rh_activation_tent_g (rh_activation_tent_lower t r) x =
               rh_activation_tent_g t x - max r (&0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_activation_tent_g; RH_ACTIVATION_TENT_BRANCH_LOWER;
              RH_ACTIVATION_LINE_LOWER_APPLY] THEN
  ASM_SMT_TAC[rh_activation_tent_lower; rh_activation_tent_j;
    RH_ACTIVATION_SUP_IMAGE_SUB; RH_ACTIVATION_TENT_FIN]);;

let RH_ACTIVATION_TENT_W_LOWER = prove
 (`!t r x. rh_activation_tent t
           ==> rh_activation_tent_w (rh_activation_tent_lower t r) x =
               rh_activation_tent_w t x - max r (&0)`,
  ASM_SMT_TAC[rh_activation_tent_w; RH_ACTIVATION_TENT_F_LOWER;
    RH_ACTIVATION_TENT_G_LOWER]);;

(* ------------------------------------------------------------------------- *)
(* Sensors: the record and its validity.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_activation_sensors_INDUCT,rh_activation_sensors_RECURSION = define_type
 "rh_activation_sensors =
    rh_activation_sensors_mk (idx->bool) (idx->rh_activation_tent)
                             (idx->L->R)";;

(* The type rh_activation_sensors over idx and the integers.                 *)
new_type_abbrev("rh_int_sensors",`:(idx,int)rh_activation_sensors`);;

let rh_activation_sensors_i = define
 `rh_activation_sensors_i
    (rh_activation_sensors_mk ix tent (z:idx->L->R)) = ix`;;

let rh_activation_sensors_tent = define
 `rh_activation_sensors_tent
    (rh_activation_sensors_mk ix tent (z:idx->L->R)) = tent`;;

let rh_activation_sensors_z = define
 `rh_activation_sensors_z
    (rh_activation_sensors_mk ix tent (z:idx->L->R)) = z`;;

let rh_activation_sensors = new_definition
 `rh_activation_sensors (S:(L,R)rh_activation_sensors) <=>
        FINITE (rh_activation_sensors_i S) /\
        !i. i IN rh_activation_sensors_i S
            ==> rh_activation_tent (rh_activation_sensors_tent S i)`;;

(* ------------------------------------------------------------------------- *)
(* Empty family, case split on disjoint sums, append, lower, damp.           *)
(* ------------------------------------------------------------------------- *)

let rh_activation_sensors_empty = new_definition
 `rh_activation_sensors_empty:(L,R)rh_activation_sensors =
        rh_activation_sensors_mk {} (\i. ARB) (\i. ARB)`;;

let rh_activation_sensors_elim = new_definition
 `rh_activation_sensors_elim (f:idx->B) (g:idx->B) (x:idx) =
        if ?a. x = ixinl a then f (@a. x = ixinl a)
        else g (@b. x = ixinr b)`;;

let RH_ACTIVATION_SENSORS_ELIM = prove
 (`(!(f:idx->B) g a. rh_activation_sensors_elim f g (ixinl a) = f a) /\
   (!(f:idx->B) g b. rh_activation_sensors_elim f g (ixinr b) = g b)`,
  ASM_SMT_TAC[rh_activation_sensors_elim; TR_BASIC_IXSUM_INJ]);;

let rh_activation_sensors_append = new_definition
 `rh_activation_sensors_append (S:(L,R)rh_activation_sensors) S' =
        rh_activation_sensors_mk
          (ixsum (rh_activation_sensors_i S) (rh_activation_sensors_i S'))
          (rh_activation_sensors_elim (rh_activation_sensors_tent S)
                                      (rh_activation_sensors_tent S'))
          (rh_activation_sensors_elim (rh_activation_sensors_z S)
                                      (rh_activation_sensors_z S'))`;;

let rh_activation_sensors_lower = new_definition
 `rh_activation_sensors_lower (S:(L,R)rh_activation_sensors) (r:idx->real) =
        rh_activation_sensors_mk (rh_activation_sensors_i S)
          (\i. rh_activation_tent_lower (rh_activation_sensors_tent S i) (r i))
          (rh_activation_sensors_z S)`;;

let rh_activation_sensors_damp = new_definition
 `rh_activation_sensors_damp (S:(L,R)rh_activation_sensors)
                             (r:idx->real) (p:idx->real) (q:idx->real) =
        rh_activation_sensors_mk (rh_activation_sensors_i S)
          (\i. rh_activation_tent_damp (rh_activation_sensors_tent S i)
                                       (r i) (p i) (q i))
          (rh_activation_sensors_z S)`;;

let rh_activation_sensors_has = new_definition
 `rh_activation_sensors_has (S:(L,R)rh_activation_sensors) (z:L->R) t <=>
        ?i. i IN rh_activation_sensors_i S /\
            rh_activation_sensors_z S i = z /\
            rh_activation_sensors_tent S i = t`;;

(* ------------------------------------------------------------------------- *)
(* Properties.                                                               *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_SENSORS_EMPTY = prove
 (`rh_activation_sensors
     (rh_activation_sensors_empty:(L,R)rh_activation_sensors)`,
  REWRITE_TAC[rh_activation_sensors; rh_activation_sensors_empty;
              rh_activation_sensors_i; FINITE_EMPTY; NOT_IN_EMPTY]);;

let RH_ACTIVATION_SENSORS_APPEND = prove
 (`!S S':(L,R)rh_activation_sensors.
        rh_activation_sensors S /\ rh_activation_sensors S'
        ==> rh_activation_sensors (rh_activation_sensors_append S S')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_sensors; rh_activation_sensors_append;
              rh_activation_sensors_i; rh_activation_sensors_tent] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; TR_BASIC_IN_IXSUM;
              RH_ACTIVATION_SENSORS_ELIM]);;

let RH_ACTIVATION_SENSORS_LOWER = prove
 (`!(S:(L,R)rh_activation_sensors) r.
        rh_activation_sensors S
        ==> rh_activation_sensors (rh_activation_sensors_lower S r)`,
  ASM_SMT_TAC[rh_activation_sensors; rh_activation_sensors_lower;
    rh_activation_sensors_i; rh_activation_sensors_tent;
      RH_ACTIVATION_TENT_LOWER]);;

let RH_ACTIVATION_SENSORS_DAMP = prove
 (`!(S:(L,R)rh_activation_sensors) r p q.
        rh_activation_sensors S
        ==> rh_activation_sensors (rh_activation_sensors_damp S r p q)`,
  ASM_SMT_TAC[rh_activation_sensors; rh_activation_sensors_damp;
    rh_activation_sensors_i; rh_activation_sensors_tent;
      RH_ACTIVATION_TENT_DAMP]);;

let RH_ACTIVATION_SENSORS_HAS = prove
 (`!(S:(L,R)rh_activation_sensors) i.
        i IN rh_activation_sensors_i S
        ==> rh_activation_sensors_has S (rh_activation_sensors_z S i)
                                        (rh_activation_sensors_tent S i)`,
  REWRITE_TAC[rh_activation_sensors_has] THEN MESON_TAC[]);;

let RH_ACTIVATION_SENSORS_HAS_INL = prove
 (`!(S:(L,R)rh_activation_sensors) S' z t.
        rh_activation_sensors_has S z t
        ==> rh_activation_sensors_has (rh_activation_sensors_append S S') z t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_sensors_has; rh_activation_sensors_append;
              rh_activation_sensors_i; rh_activation_sensors_tent;
              rh_activation_sensors_z] THEN
  ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_ACTIVATION_SENSORS_ELIM]);;

let RH_ACTIVATION_SENSORS_HAS_INR = prove
 (`!(S:(L,R)rh_activation_sensors) S' z t.
        rh_activation_sensors_has S z t
        ==> rh_activation_sensors_has (rh_activation_sensors_append S' S) z t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_sensors_has; rh_activation_sensors_append;
              rh_activation_sensors_i; rh_activation_sensors_tent;
              rh_activation_sensors_z] THEN
  ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; RH_ACTIVATION_SENSORS_ELIM]);;

let RH_ACTIVATION_SENSORS_LOWER_APPEND = prove
 (`!(S:(L,R)rh_activation_sensors) S' r r'.
        rh_activation_sensors_lower (rh_activation_sensors_append S S')
                                    (rh_activation_sensors_elim r r') =
        rh_activation_sensors_append (rh_activation_sensors_lower S r)
                                     (rh_activation_sensors_lower S' r')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_activation_sensors_lower; rh_activation_sensors_append;
              rh_activation_sensors_i; rh_activation_sensors_tent;
              rh_activation_sensors_z] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[rh_activation_sensors_elim]);;

let RH_ACTIVATION_SENSORS_SUM_APPEND = prove
 (`!(S:(L,R)rh_activation_sensors) S' (f:idx->real).
        FINITE (rh_activation_sensors_i S) /\
        FINITE (rh_activation_sensors_i S')
        ==> sum (rh_activation_sensors_i (rh_activation_sensors_append S S'))
                f =
            sum (rh_activation_sensors_i S) (\i. f (ixinl i)) +
            sum (rh_activation_sensors_i S') (\i. f (ixinr i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_activation_sensors_append; rh_activation_sensors_i; ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ; SUM_IMAGE;
    o_DEF]);;

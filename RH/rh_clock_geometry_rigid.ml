(* ========================================================================= *)
(* Transfer of finite geometry to compactified momenta.                      *)
(*                                                                           *)
(* The rigid approximation filter of a momentum P on the plane remembers all *)
(* comparisons of the linear coordinates of P with real numbers (including   *)
(* equalities). It is nontrivial, finer than ordinary approximation, equal   *)
(* to the principal filter at a planar point, and summands of a closed sum   *)
(* admit joint rigid realizations (RH_MOMENTUM_SUMS_TO_REALIZE). Stable      *)
(* predicates and stable observables are those whose truth survives rigid    *)
(* approximation.                                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Momenta: RH/rh_activation_transfer_defs.ml. Filters are nets as in     *)
(*    Tensor/lib_nets.ml and RH/rh_clock_geometry_rigid_base.ml: f tends to  *)
(*    F along l is lib_tendsto f l F, convergence to a point is limit,       *)
(*    nontrivial is ~trivial_limit; the filter of extended reals             *)
(*    approaching t is rh_rigid_approx_at_value t and the rigid              *)
(*    approximation filter of a family of observations is                    *)
(*    rh_rigid_approx_approx.                                                *)
(*  - The rigid approximation filter of P is rh_momentum_rigid P :           *)
(*    (real^2)net. That rh_momentum_rigid (rh_momentum_of x) is the          *)
(*    principal filter at x is stated as: eventually p along it iff p x      *)
(*    (RH_MOMENTUM_RIGID_OF).                                                *)
(*  - In RH_MOMENTUM_EXISTS_TENDSTO_RIGID_FAMILY_GEN the finite-dimensional  *)
(*    space is real^N and the linear maps f i are functions with             *)
(*    linear (f i). In RH_MOMENTUM_SUMS_TO_EXISTS_TENDSTO_RIGID the net is   *)
(*    on pairs real^2#real^2.                                                *)
(*  - Stable predicates are rh_momentum_stable p; an observable f is stable  *)
(*    (rh_momentum_stable_obs f) when for every real x the predicates        *)
(*    f P <= x and x <= f P are stable. RH_MOMENTUM_STABLE_BALL is over a    *)
(*    finite set.                                                            *)
(*  - RH_MOMENTUM_NET_OF_CLOSURE is an internal lemma. The proofs use        *)
(*    RH_MOMENTUM_OF_COORD of RH/rh_activation_transfer_momentum.ml.         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_transfer_defs.ml";;
needs "RH/rh_clock_geometry_rigid_base.ml";;
needs "RH/rh_activation_transfer_momentum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rigid approximation filter of a momentum.                             *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_LIMIT_COORDS = prove
 (`!(f:A->momentum) P net.
        limit rh_momentum_topology f P net <=>
        !u. limit lib_ereal_topology (\x. rh_momentum_coord (f x) u)
                  (rh_momentum_coord P u) net`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `limit rh_momentum_pi_topology (\x. rh_momentum_coord ((f:A->momentum) x))
          (rh_momentum_coord P) net` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[limit; RH_MOMENTUM_TOPOLOGY_TOPSPACE; IN_UNIV;
                RH_MOMENTUM_PI_TOPOLOGY_TOPSPACE;
                RH_MOMENTUM_TOPOLOGY_OPEN_IN] THEN
    EQ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[];
      UNDISCH_TAC `(P:momentum) IN u` THEN ASM_SIMP_TAC[IN_ELIM_THM]];
    REWRITE_TAC[rh_momentum_pi_topology; LIMIT_COMPONENTWISE;
                EXTENSIONAL_UNIV; IN_UNIV; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
                LIB_EREAL_TOPSPACE; CARTESIAN_PRODUCT_UNIV; EVENTUALLY_TRUE]]);;

let RH_MOMENTUM_NET_OF_CLOSURE = prove
 (`!(top:B topology) (g:A->B) b.
        b IN top closure_of (IMAGE g (:A))
        ==> ?n. ~trivial_limit n /\ limit top g b n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fb = IMAGE (\u. {a:A | (g:A->B) a IN u})
                         {u | open_in top u /\ (b:B) IN u}` THEN
  SUBGOAL_THEN `!s t. s IN fb /\ t IN fb ==> (s:A->bool) INTER t IN fb`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `x INTER x':B->bool` THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `lib_net_of (fb:(A->bool)->bool)` THEN
  ASM_SIMP_TAC[GSYM EVENTUALLY_FALSE; LIB_EVENTUALLY_NET_OF; limit] THEN
  SUBGOAL_THEN `(b:B) IN topspace top` ASSUME_TAC THENL
   [ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM; NOT_EXISTS_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IMAGE_EQ_EMPTY; MEMBER_NOT_EMPTY; OPEN_IN_TOPSPACE];
      X_GEN_TAC `s:A->bool` THEN
      REWRITE_TAC[TAUT `~a \/ ~b <=> a ==> ~b`] THEN
      EXPAND_TAC "fb" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:B->bool` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; NOT_FORALL_THM] THEN
      UNDISCH_TAC `(b:B) IN top closure_of IMAGE (g:A->B) (:A)` THEN
      ASM_SIMP_TAC[IN_CLOSURE_OF; EXISTS_IN_IMAGE; IN_UNIV]];
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `{a:A | (g:A->B) a IN u}` THEN
    ASM_SMT_TAC[IN_IMAGE]]);;

let rh_momentum_rigid = new_definition
 `rh_momentum_rigid (P:momentum) =
    rh_rigid_approx_approx
      (\(u:real^2) (x:real^2). rh_momentum_coord (rh_momentum_of x) u)
      (rh_momentum_coord P)`;;

let RH_MOMENTUM_TENDSTO_RIGID_IFF = prove
 (`!(f:A->real^2) l (P:momentum).
        lib_tendsto f l (rh_momentum_rigid P) <=>
        !u. lib_tendsto (\x. rh_momentum_coord (rh_momentum_of (f x)) u) l
                        (rh_rigid_approx_at_value (rh_momentum_coord P u))`,
  REWRITE_TAC[rh_momentum_rigid; RH_RIGID_APPROX_TENDSTO_APPROX]);;

let RH_MOMENTUM_TENDSTO_RIGID_COORD = prove
 (`!(P:momentum) u.
        lib_tendsto (\x. rh_momentum_coord (rh_momentum_of x) u)
                    (rh_momentum_rigid P)
                    (rh_rigid_approx_at_value (rh_momentum_coord P u))`,
  ASM_SMT_TAC[rh_momentum_rigid; RH_RIGID_APPROX_TENDSTO_OBS]);;

let RH_MOMENTUM_TENDSTO_RIGID_OF = prove
 (`!P:momentum.
        limit rh_momentum_topology rh_momentum_of P (rh_momentum_rigid P)`,
  ASM_SMT_TAC[RH_MOMENTUM_LIMIT_COORDS;
    RH_RIGID_APPROX_LIMIT_OF_TENDSTO_AT_VALUE; RH_MOMENTUM_TENDSTO_RIGID_COORD]);;

let RH_MOMENTUM_RIGID_NE_BOT = prove
 (`!P:momentum. ~trivial_limit (rh_momentum_rigid P)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`rh_momentum_pi_topology`; `rh_eval_momentum`;
                 `rh_momentum_coord P`] RH_MOMENTUM_NET_OF_CLOSURE) THEN
  REWRITE_TAC[GSYM rh_momentum; RH_MOMENTUM_COORD_IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:(real^2)net` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[rh_momentum_rigid; RH_MOMENTUM_OF_COORD] THEN
  MP_TAC(ISPECL [`\(u:real^2) (y:real^2). u dot y`; `\x:real^2. x`;
                 `n:(real^2)net`; `rh_momentum_coord P`]
    RH_RIGID_APPROX_APPROX_NE_BOT) THEN
  REWRITE_TAC[LINEAR_LIFT_DOT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real^2` THEN
  UNDISCH_TAC `limit rh_momentum_pi_topology rh_eval_momentum
                     (rh_momentum_coord P) n` THEN
  ASM_SIMP_TAC[rh_momentum_pi_topology; LIMIT_COMPONENTWISE; IN_UNIV;
    rh_eval_momentum]);;

let RH_MOMENTUM_RIGID_OF = prove
 (`!(x:real^2) p.
        eventually p (rh_momentum_rigid (rh_momentum_of x)) <=> p x`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `eventually (\y:real^2. y = x)
                           (rh_momentum_rigid (rh_momentum_of x))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!i. 1 <= i /\ i <= 2
          ==> eventually (\y:real^2. y$i = x$i)
                         (rh_momentum_rigid (rh_momentum_of x))`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`rh_momentum_of x`; `basis i:real^2`]
        RH_MOMENTUM_TENDSTO_RIGID_COORD) THEN
      REWRITE_TAC[lib_tendsto; RH_MOMENTUM_OF_COORD] THEN
      DISCH_THEN(MP_TAC o SPEC `\v. v = lib_ereal(basis i dot (x:real^2))`) THEN
      ASM_SIMP_TAC[RH_RIGID_APPROX_EVENTUALLY_EQ; LIB_EREAL_INJ; DOT_BASIS;
        DIMINDEX_2];
      REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`;
        TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`; FORALL_AND_THM;
        FORALL_UNWIND_THM2; GSYM EVENTUALLY_AND] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2]];
    ALL_TAC] THEN
  ASM_SMT_TAC[EVENTUALLY_HAPPENS; EVENTUALLY_AND; RH_MOMENTUM_RIGID_NE_BOT;
    EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Simultaneous rigid approximation and joint realization.                   *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_EXISTS_TENDSTO_RIGID_FAMILY_GEN = prove
 (`!(f:I->real^N->real^2) (l:A net) (xx:A->real^N) (P:I->momentum).
        (!i. linear (f i)) /\ ~trivial_limit l /\
        (!i. limit rh_momentum_topology (\a. rh_momentum_of (f i (xx a)))
                   (P i) l)
        ==> ?m:(real^N)net.
              ~trivial_limit m /\
              !i. lib_tendsto (f i) m (rh_momentum_rigid (P i))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_MOMENTUM_LIMIT_COORDS; RH_MOMENTUM_OF_COORD]) THEN
  EXISTS_TAC
   `rh_rigid_approx_approx
      (\(k:I#real^2) (y:real^N). lib_ereal(SND k dot f (FST k) y))
      (\k. rh_momentum_coord ((P:I->momentum) (FST k)) (SND k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_RIGID_APPROX_APPROX_NE_BOT THEN
    ASM_SMT_TAC[o_DEF; LINEAR_COMPOSE; LINEAR_LIFT_DOT];
    X_GEN_TAC `i:I` THEN REWRITE_TAC[RH_MOMENTUM_TENDSTO_RIGID_IFF] THEN
    X_GEN_TAC `u:real^2` THEN
    MP_TAC(ISPECL
     [`\(k:I#real^2) (y:real^N). lib_ereal(SND k dot f (FST k) y)`;
      `\k. rh_momentum_coord ((P:I->momentum) (FST k)) (SND k)`;
      `(i:I,u:real^2)`] RH_RIGID_APPROX_TENDSTO_OBS) THEN
    REWRITE_TAC[RH_MOMENTUM_OF_COORD]]);;

let RH_MOMENTUM_SUMS_TO_EXISTS_TENDSTO_RIGID = prove
 (`!P Q R:momentum.
        rh_momentum_sums_to P Q R
        ==> ?l:(real^2#real^2)net.
              ~trivial_limit l /\
              lib_tendsto FST l (rh_momentum_rigid P) /\
              lib_tendsto SND l (rh_momentum_rigid Q) /\
              lib_tendsto (\z. FST z + SND z) l (rh_momentum_rigid R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`prod_topology rh_momentum_topology
       (prod_topology rh_momentum_topology rh_momentum_topology)`;
    `\j:real^2#real^2. rh_momentum_of (FST j),rh_momentum_of (SND j),
                       rh_momentum_of (FST j + SND j)`;
    `(P:momentum,Q:momentum,R:momentum)`] RH_MOMENTUM_NET_OF_CLOSURE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `rh_momentum_sums_to P Q R` THEN
    REWRITE_TAC[rh_momentum_sums_to] THEN
    MATCH_MP_TAC(MESON[]
     `!s t (x:momentum#momentum#momentum)
       (c:(momentum#momentum#momentum->bool)->momentum#momentum#momentum->bool).
        s = t ==> x IN c s ==> x IN c t`) THEN
    ASM_SIMP_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:(real^2#real^2)net` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LIMIT_PAIRWISE; o_DEF; FST; SND]) THEN
  MP_TAC(ISPECL
   [`\i:num. if i = 0 then fstcart
             else if i = 1 then sndcart
             else (\z:real^(2,2)finite_sum. fstcart z + sndcart z)`;
    `n:(real^2#real^2)net`;
    `\j:real^2#real^2. pastecart (FST j) (SND j):real^(2,2)finite_sum`;
    `\i:num. if i = 0 then P else if i = 1 then Q else R:momentum`]
   RH_MOMENTUM_EXISTS_TENDSTO_RIGID_FAMILY_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i = 1` THEN
    ASM_SIMP_TAC[LINEAR_FSTCART; LINEAR_SNDCART; FSTCART_PASTECART;
      SNDCART_PASTECART; LINEAR_COMPOSE_ADD];
    DISCH_THEN(X_CHOOSE_THEN `m:(real^(2,2)finite_sum)net` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RH_MOMENTUM_TENDSTO_RIGID_IFF] o
    check (fun th -> free_in `m:(real^(2,2)finite_sum)net` (concl th) &&
                     is_forall (concl th))) THEN
  REWRITE_TAC[COND_RATOR] THEN DISCH_TAC THEN
  ABBREV_TAC
   `L = rh_rigid_approx_approx
         (\(k:num#real^2) (z:real^2#real^2).
            rh_momentum_coord
              (rh_momentum_of (if FST k = 0 then FST z
                               else if FST k = 1 then SND z
                               else FST z + SND z)) (SND k))
         (\k. rh_momentum_coord (if FST k = 0 then P
                                 else if FST k = 1 then Q else R) (SND k))` THEN
  EXISTS_TAC `L:(real^2#real^2)net` THEN
  REWRITE_TAC[RH_MOMENTUM_TENDSTO_RIGID_IFF] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\z:real^(2,2)finite_sum. fstcart z,sndcart z`;
                   `m:(real^(2,2)finite_sum)net`; `L:(real^2#real^2)net`]
      LIB_TENDSTO_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "L" THEN
    ASM_SIMP_TAC[RH_RIGID_APPROX_TENDSTO_APPROX];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  X_GEN_TAC `u:real^2` THEN EXPAND_TAC "L" THEN
  MP_TAC(ISPECL
   [`\(k:num#real^2) (z:real^2#real^2).
          rh_momentum_coord
            (rh_momentum_of (if FST k = 0 then FST z
                             else if FST k = 1 then SND z
                             else FST z + SND z)) (SND k)`;
    `\k. rh_momentum_coord (if FST k = 0 then P
                            else if FST k = 1 then Q else R) (SND k)`]
   RH_RIGID_APPROX_TENDSTO_OBS) THENL
   [DISCH_THEN(MP_TAC o SPEC `(0,u:real^2)`);
    DISCH_THEN(MP_TAC o SPEC `(1,u:real^2)`);
    DISCH_THEN(MP_TAC o SPEC `(2,u:real^2)`)] THEN
  REWRITE_TAC[ARITH]);;

let RH_MOMENTUM_SUMS_TO_REALIZE = prove
 (`!(P:momentum) Q R p q r.
        rh_momentum_sums_to P Q R /\
        eventually p (rh_momentum_rigid P) /\
        eventually q (rh_momentum_rigid Q) /\
        eventually r (rh_momentum_rigid R)
        ==> ?x y:real^2. p x /\ q y /\ r (x + y)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RH_MOMENTUM_SUMS_TO_EXISTS_TENDSTO_RIGID) THEN
  REWRITE_TAC[lib_tendsto] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(real^2#real^2)net` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:(real^2#real^2)net`;
                 `\z:real^2#real^2. p (FST z) /\ q (SND z) /\
                                    r (FST z + SND z)`] EVENTUALLY_HAPPENS) THEN
  ASM_SIMP_TAC[EVENTUALLY_AND; EXISTS_PAIR_THM]);;

(* ------------------------------------------------------------------------- *)
(* Stable predicates.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_momentum_stable = new_definition
 `rh_momentum_stable (p:momentum->bool) <=>
    !P. eventually (\x. p (rh_momentum_of x) <=> p P) (rh_momentum_rigid P)`;;

let RH_MOMENTUM_STABLE_EVENTUALLY = prove
 (`!p (P:momentum).
        rh_momentum_stable p /\ p P
        ==> eventually (\x. p (rh_momentum_of x)) (rh_momentum_rigid P)`,
  ASM_SMT_TAC[rh_momentum_stable; EVENTUALLY_MONO]);;

let RH_MOMENTUM_STABLE_CONST = prove
 (`!r. rh_momentum_stable (\P:momentum. r)`,
  REWRITE_TAC[rh_momentum_stable; EVENTUALLY_TRUE]);;

let RH_MOMENTUM_STABLE_CONGR = prove
 (`!p q. rh_momentum_stable p /\ (!P:momentum. p P <=> q P)
         ==> rh_momentum_stable q`,
  ASM_SMT_TAC[FUN_EQ_THM]);;

let RH_MOMENTUM_STABLE_NOT = prove
 (`!p. rh_momentum_stable p ==> rh_momentum_stable (\P:momentum. ~p P)`,
  ASM_SMT_TAC[rh_momentum_stable; EVENTUALLY_MONO]);;

let RH_MOMENTUM_STABLE_AND = prove
 (`!p q. rh_momentum_stable p /\ rh_momentum_stable q
         ==> rh_momentum_stable (\P:momentum. p P /\ q P)`,
  REWRITE_TAC[rh_momentum_stable] THEN ASM_SMT_TAC[EVENTUALLY_AND;
    EVENTUALLY_MONO]);;

let RH_MOMENTUM_STABLE_BALL = prove
 (`!(s:I->bool) (r:I->momentum->bool).
        FINITE s /\ (!i. i IN s ==> rh_momentum_stable (r i))
        ==> rh_momentum_stable (\P. !i. i IN s ==> r i P)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s:I->bool = {}` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY; RH_MOMENTUM_STABLE_CONST] THEN
  REWRITE_TAC[rh_momentum_stable] THEN X_GEN_TAC `P:momentum` THEN
  MP_TAC(ISPECL [`rh_momentum_rigid P`;
                 `\i:I x:real^2. r i (rh_momentum_of x) <=> r i P`;
                 `s:I->bool`] EVENTUALLY_FORALL) THEN
  ASM_SMT_TAC[rh_momentum_stable; EVENTUALLY_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Stable observables.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_momentum_stable_obs = new_definition
 `rh_momentum_stable_obs (f:momentum->lib_ereal) <=>
    (!x. rh_momentum_stable (\P. lib_ereal_le (f P) (lib_ereal x))) /\
    (!x. rh_momentum_stable (\P. lib_ereal_le (lib_ereal x) (f P)))`;;

let RH_MOMENTUM_STABLE_OBS_COORD = prove
 (`!u:real^2. rh_momentum_stable_obs (\P. rh_momentum_coord P u)`,
  ASM_SMT_TAC[rh_momentum_stable_obs; rh_momentum_stable;
    RH_MOMENTUM_TENDSTO_RIGID_COORD; lib_tendsto; RH_RIGID_APPROX_EVENTUALLY_CMP;
    EVENTUALLY_MONO]);;

let RH_MOMENTUM_STABLE_OBS_S = prove
 (`rh_momentum_stable_obs rh_momentum_s`,
  ASM_SMT_TAC[FUN_EQ_THM; rh_momentum_s; RH_MOMENTUM_STABLE_OBS_COORD]);;

let RH_MOMENTUM_STABLE_OBS_LT = prove
 (`!f x. rh_momentum_stable_obs f
         ==> rh_momentum_stable
               (\P:momentum. lib_ereal_lt (f P) (lib_ereal x))`,
  REWRITE_TAC[rh_momentum_stable_obs] THEN ASM_SMT_TAC[RH_MOMENTUM_STABLE_CONGR;
    RH_MOMENTUM_STABLE_NOT; LIB_EREAL_NOT_LE]);;

let RH_MOMENTUM_STABLE_OBS_GT = prove
 (`!f x. rh_momentum_stable_obs f
         ==> rh_momentum_stable
               (\P:momentum. lib_ereal_lt (lib_ereal x) (f P))`,
  REWRITE_TAC[rh_momentum_stable_obs] THEN ASM_SMT_TAC[RH_MOMENTUM_STABLE_CONGR;
    RH_MOMENTUM_STABLE_NOT; LIB_EREAL_NOT_LE]);;

let RH_MOMENTUM_STABLE_OBS_EQ = prove
 (`!f x. rh_momentum_stable_obs f
         ==> rh_momentum_stable (\P:momentum. f P = lib_ereal x)`,
  REWRITE_TAC[rh_momentum_stable_obs] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_MOMENTUM_STABLE_CONGR THEN
  EXISTS_TAC `\P:momentum. lib_ereal_le (f P) (lib_ereal x) /\
                           lib_ereal_le (lib_ereal x) (f P)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_MOMENTUM_STABLE_AND THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LIB_EREAL_LE_ANTISYM]]);;

(* ------------------------------------------------------------------------- *)
(* Comparisons of inner products in rigid approximation.                     *)
(* ------------------------------------------------------------------------- *)

let RH_MOMENTUM_EVENTUALLY_INNER_LE_IFF = prove
 (`!(P:momentum) u b.
        eventually
          (\x. u dot x <= b <=>
               lib_ereal_le (rh_momentum_coord P u) (lib_ereal b))
          (rh_momentum_rigid P)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC_ALL RH_MOMENTUM_STABLE_OBS_COORD) THEN
  ASM_SIMP_TAC[rh_momentum_stable_obs; rh_momentum_stable; RH_MOMENTUM_OF_COORD;
    LIB_EREAL_LE]);;

let RH_MOMENTUM_EVENTUALLY_INNER_GE_IFF = prove
 (`!(P:momentum) u b.
        eventually
          (\x. b <= u dot x <=>
               lib_ereal_le (lib_ereal b) (rh_momentum_coord P u))
          (rh_momentum_rigid P)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC_ALL RH_MOMENTUM_STABLE_OBS_COORD) THEN
  ASM_SIMP_TAC[rh_momentum_stable_obs; rh_momentum_stable; RH_MOMENTUM_OF_COORD;
    LIB_EREAL_LE]);;

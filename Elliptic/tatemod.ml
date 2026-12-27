(* ========================================================================= *)
(* The q-power Frobenius pi(x,y) = (x^q, y^q) on the points of an elliptic   *)
(* curve (ec_qfrob).                                                         *)
(*                                                                           *)
(* Over an algebraically closed field f, for q a power of the                *)
(* characteristic and E with coefficients fixed by pi, pi is a group         *)
(* automorphism of E(f) with finitely many fixed points (EC_QFROB_HOM). At   *)
(* a point P of E, pi(P) is the specialization of pi(xi), xi the generic     *)
(* point (TMC_FSPEC_QPOW). For a finite field f inside a field k and         *)
(* q = #f, the elements of k fixed by z |-> z^q are the elements of f        *)
(* (TME_FIXED_FIELD).                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 68 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecdual.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_tatemod_iface = !the_interface;;
let ellport_tatemod_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The q-power Frobenius on points: (x,y) |-> (x^q,y^q).                    *)

let ec_qfrob = define
 `ec_qfrob (k:A ring) (q:num) (p:(A#A)option) =
        ec_map (\z. ring_pow k z q) p`;;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius on points is an automorphism.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The q-power map for q = p^r, r >= 1: an automorphism of an algebraically *)
(* closed field of characteristic p, with finitely many fixed points.        *)
(* ------------------------------------------------------------------------- *)

let TMC_QPOW_GE2 = prove
 (`!p r. prime p /\ 1 <= r ==> 2 <= p EXP r`,
  ASM_SMT_TAC[PRIME_GE_2; LE_TRANS; EXP_1; LE_EXP]);;

let TMC_QPOW_AUTO = prove
 (`!f:A ring q.
        algebraically_closed_field f /\ prime(ring_char f) /\
        (?r. 1 <= r /\ q = ring_char f EXP r)
        ==> 2 <= q /\ ring_automorphism f (\z. ring_pow f z q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  ASM_SIMP_TAC[TMC_QPOW_GE2] THEN
  SUBGOAL_THEN
   `ring_automorphism f (\z. ring_pow (f:A ring) z (ring_char f))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_automorphism f (\z. ring_pow (f:A ring) z (ring_char f EXP n))`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN MATCH_MP_TAC RING_AUTOMORPHISM_EQ THENL
   [EXISTS_TAC `\z:A. z` THEN
    SIMP_TAC[RING_AUTOMORPHISM_ID; EXP; RING_POW_1];
    EXISTS_TAC `(\z. ring_pow f z (ring_char f)) o
                (\z. ring_pow (f:A ring) z (ring_char f EXP n))` THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_COMPOSE; o_THM; RING_POW_POW; EXP;
      MULT_AC]]);;

let TMC_QPOW_FIXED_FINITE = prove
 (`!f:A ring q.
        integral_domain f /\ 2 <= q
        ==> FINITE {z | z IN ring_carrier f /\ ring_pow f z q = z}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `ring_0 f INSERT
    {z:A | z IN ring_carrier f /\ ring_pow f z (q - 1) = ring_1 f}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; ROOTS_OF_UNITY_BOUND;
               ARITH_RULE `2 <= q ==> 1 <= q - 1`] THEN
  ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; RING_POW; RING_1; RING_MUL_RID;
    ring_pow]);;

(* ------------------------------------------------------------------------- *)
(* A ring automorphism of f fixing the coefficients is an automorphism of    *)
(* E(f).                                                                     *)
(* ------------------------------------------------------------------------- *)

let TMC_EC_MAP_AUTOMORPHISM = prove
 (`!f a1 a2 a3 a4 a6 (h:A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_automorphism f h /\
        h a1 = a1 /\ h a2 = a2 /\ h a3 = a3 /\ h a4 = a4 /\ h a6 = a6
        ==> group_automorphism (ec_group(f,a1,a2,a3,a4,a6)) (ec_map h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_monomorphism(f,f) (h:A->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_automorphism; group_isomorphism] THEN
  EXISTS_TAC `ec_map (g:A->A)` THEN REWRITE_TAC[GROUP_ISOMORPHISMS] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[EC_MAP_GROUP_HOMOMORPHISM];
    ASM_SIMP_TAC[IN; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve];
    ASM_REWRITE_TAC[IN] THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[EC_CURVE_MAP];
      UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
      SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
      ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve]]]);;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius on points is an automorphism of E(f) with finitely  *)
(* many fixed points.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_QFROB_HOM = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6
        ==> group_automorphism (ec_group(f,a1,a2,a3,a4,a6)) (ec_qfrob f q) /\
            FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_qfrob f q p = p}`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ec_qfrob f q = ec_map (\z. ring_pow (f:A ring) z q)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ec_qfrob]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN ASM_SIMP_TAC[TMC_QPOW_AUTO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TMC_QPOW_FIXED_FINITE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; TMC_QPOW_AUTO] THEN
  ABBREV_TAC
   `R = {z | z IN ring_carrier f /\ ring_pow (f:A ring) z q = z}` THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `NONE INSERT IMAGE SOME {(x:A,y:A) | x IN R /\ y IN R}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_PRODUCT; SUBSET;
    FORALL_OPTION_THM; FORALL_PAIR_THM; IN_ELIM_THM; IN_INSERT;
    IN_IMAGE; option_DISTINCT; option_INJ; UNWIND_THM1] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  REWRITE_TAC[ec_map; ec_curve; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  EXPAND_TAC "R" THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of pi(xi), xi the generic point.                       *)
(* ------------------------------------------------------------------------- *)

let TMC_FSPEC_QPOW = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                      (ec_generic(f,a1,a2,a3,a4,a6))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_qfrob f q (SOME(x0,y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `x0:A`; `q:num`] EC_FAT_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                 `y0:A`; `q:num`] EC_FAT_POW) THEN
  ASM_SMT_TAC[ec_generic; ec_map; ec_fdef; ec_fspec; ec_qfrob; EC_FAT_FREG;
    EC_FVAL; EC_FAT_GENERIC]);;

(* ------------------------------------------------------------------------- *)
(* The fixed field of the q-power map.                                       *)
(* ------------------------------------------------------------------------- *)

(* Over a finite field f inside a field k, the fixed points of z |-> z^q     *)
(* (q = #f) are the elements of f.                                           *)

let TME_FIXED_FIELD = prove
 (`!f (k:B ring) (h:A->B) z.
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_homomorphism(f,k) h /\
        z IN ring_carrier k /\ ring_pow k z (CARD(ring_carrier f)) = z
        ==> ?c. c IN ring_carrier f /\ h c = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `f:A ring`; `k:B ring`]
    FINITE_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; IN_IMAGE]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_tatemod_iface;;
type_invention_error := ellport_tatemod_tie;;

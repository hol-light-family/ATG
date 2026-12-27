(* ========================================================================= *)
(* Formulas for the multiples of a point of y^2 = x^3 + A x^2 + B x + C      *)
(* over a number field, in the language of nfdioph.ml, for the diophantine   *)
(* definitions of shlapentokh.ml (after B. Poonen, Using elliptic curves of  *)
(* rank one towards the undecidability of Hilbert's Tenth Problem over       *)
(* rings of algebraic integers, ANTS-V, LNCS 2369 (2002)).                   *)
(*                                                                           *)
(* qchain A B C v j says that the point P with coordinates the variables     *)
(* v 1 0, v 1 1 is on the curve and that the points with coordinates v i 0,  *)
(* v i 1 are the multiples i P for i <= j + 1, each the sum of P and the     *)
(* one before by a chord or tangent step qstep with slope v i 2              *)
(* (QCHAIN_SOUND, QCHAIN_COMPLETE). pprod n and ppow t n are the terms       *)
(* (mu + 1)...(mu + n), for mu the variable 0, and t^n.                      *)
(*                                                                           *)
(* Also: Q embeds in every number field (RATIONAL_FIELD_EMBEDDING), and in   *)
(* a finitely generated abelian group of rank at most 1 a fixed multiple of  *)
(* every element is a multiple of a given element of infinite order          *)
(* (GROUP_RANK_ONE_MULTIPLE).                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 65 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/ecweil.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_poonen_iface = !the_interface;;
let ellport_poonen_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Q in a number field, and groups of rank at most 1.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The embedding of Q into a number field.                                   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_FIELD_PRIME_SUBFIELD = prove
 (`subfield_generated rational_field {} = rational_field`,
  ACCEPT_TAC SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY);;

let RATIONAL_FIELD_EMBEDDING = prove
 (`!k:A ring.
        number_field k
        ==> ?h. ring_monomorphism(rational_field,k) h /\
                !m. h(real_of_int m) = ring_of_int k m`,
  ASM_SMT_TAC[NUMBER_FIELD_ALT; PRIME_SUBFIELD_HOMOMORPHISM_EXISTS;
    FIELD_RATIONAL_FIELD; RING_CHAR_RATIONAL_FIELD;
    RATIONAL_FIELD_PRIME_SUBFIELD; FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1;
    RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL; RATIONAL_FIELD_OF_INT;
    RING_HOMOMORPHISM_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* In a finitely generated abelian group of rank at most 1, a fixed multiple *)
(* of every element is a multiple of a given element of infinite order.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_RANK_ONE_MULTIPLE = prove
 (`!G (P:A).
        abelian_group G /\ finitely_generated_group G /\
        ~(?Q. group_independent G Q 2) /\
        P IN group_carrier G /\
        (!n. ~(n = 0) ==> ~(group_pow G P n = group_id G))
        ==> ?r. ~(r = 0) /\
                !Q. Q IN group_carrier G
                    ==> ?c. group_pow G Q r = group_zpow G P c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c. group_zpow G (P:A) c = group_id G ==> c = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_EQ_ID; GROUP_ELEMENT_ORDER_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN group_carrier G
        ==> ?m c. ~(m = 0) /\ group_pow G Q m = group_zpow G (P:A) c`
  MP_TAC THENL
   [X_GEN_TAC `Q:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = 0 then (P:A) else Q` o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[NOPAIR_INDEPENDENT_2; ARITH_EQ; NOT_FORALL_THM;
      LEFT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_ZPOW; GROUP_LINV_EQ;
      INT_IMAGE; GROUP_ZPOW_NEG; GROUP_ZPOW_POW];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[finitely_generated_group]) THEN
  EXISTS_TAC `nproduct (group_carrier G INTER s) (m:A->num)` THEN
  ASM_SIMP_TAC[NPRODUCT_EQ_0; FINITE_INTER; IN_INTER] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN group_carrier(subgroup_generated G s)
        ==> Q IN group_carrier G /\
            ?c. group_pow G Q (nproduct (group_carrier G INTER s) m) =
                group_zpow G (P:A) c`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]] THENL
     [X_GEN_TAC `g:A` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A->num`; `group_carrier G INTER s:A->bool`; `g:A`]
        NPRODUCT_DELETE) THEN
      ASM_SMT_TAC[FINITE_INTER; GROUP_POW_MUL; GROUP_ZPOW_MUL;
        GROUP_ZPOW_POW];
      ASM_SMT_TAC[GROUP_ID; GROUP_POW_ID];
      ASM_SMT_TAC[GROUP_INV; GROUP_INV_POW; GROUP_ZPOW_NEG];
      ASM_SMT_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW; GROUP_ZPOW_ADD]];
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An arithmetic lemma: min(0, n v) = n min(0, v).                           *)
(* ------------------------------------------------------------------------- *)

let INT_MIN_0_LMUL = prove
 (`!n v:int. min (&0) (&n * v) = &n * min (&0) v`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&0:int <= v` THENL
   [ASM_SIMP_TAC[INT_ARITH `&0:int <= x ==> min (&0) x = &0`; INT_MUL_RZERO;
      INT_LE_MUL; INT_POS];
    SUBGOAL_THEN `&n * v:int <= &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[INT_MUL_RNEG; INT_LE_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `x:int <= &0 ==> min (&0) x = x`] THEN
    AP_TERM_TAC THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Points of y^2 = x^3 + A x^2 + B x + C with coefficient terms A, B, C      *)
(* (variables in shl_fm of shlapentokh.ml) and the step from (x,y) to        *)
(* (x',y') = (X,Y) + (x,y) with slope l (chord if x <> X, tangent if         *)
(* (x,y) = (X,Y)), as in ec_add with (X,Y) first. Arguments x, y, X, Y, l,   *)
(* x', y' are variable indices.                                              *)
(* ------------------------------------------------------------------------- *)

let qcurve = new_definition
 `qcurve A B C x y =
    Peq (Pmul (Pvar y) (Pvar y))
        (Padd (Padd (Padd (Pmul (Pmul (Pvar x) (Pvar x)) (Pvar x))
                          (Pmul A (Pmul (Pvar x) (Pvar x))))
                    (Pmul B (Pvar x)))
              C)`;;

let qstep = new_definition
 `qstep A B X Y x y l x' y' =
    Pand (Por (Pand (Pnz (Psub (Pvar x) (Pvar X)))
                    (Peq (Pmul (Pvar l) (Psub (Pvar x) (Pvar X)))
                         (Psub (Pvar y) (Pvar Y))))
              (Pand (Peq (Pvar x) (Pvar X))
               (Pand (Peq (Pvar y) (Pvar Y))
                (Pand (Pnz (Pvar Y))
                      (Peq (Pmul (Pvar l) (Padd (Pvar Y) (Pvar Y)))
                           (Padd (Padd (Pmul (Pconst (&3))
                                             (Pmul (Pvar X) (Pvar X)))
                                       (Pmul (Pmul (Pconst (&2)) A)
                                             (Pvar X)))
                                 B))))))
         (Pand (Peq (Pvar x')
                    (Psub (Psub (Psub (Pmul (Pvar l) (Pvar l)) A)
                                (Pvar X)) (Pvar x)))
               (Peq (Pvar y')
                    (Psub (Pmul (Pvar l) (Psub (Pvar X) (Pvar x')))
                          (Pvar Y))))`;;

(* The slope used by ec_add for (X,Y) + (x,y) on y^2 = x^3 + a x^2 + b x + c *)
(* (a, b elements of the field).                                             *)

let qslope = new_definition
 `qslope (k:A ring) a b X Y x y =
    if x = X
    then ring_div k
          (ring_add k
            (ring_add k (ring_mul k (ring_of_int k (&3)) (ring_mul k X X))
                        (ring_mul k (ring_mul k (ring_of_int k (&2)) a) X))
            b)
          (ring_add k Y Y)
    else ring_div k (ring_sub k y Y) (ring_sub k x X)`;;

(* Chains: the point (v 1 0,v 1 1) is on the curve and for i = 1..j the     *)
(* point i + 1 (v (i+1) 0,v (i+1) 1) is point 1 plus point i (slope v i 2). *)

let qchain = define
 `(qchain A B C (v:num->num->num) 0 = qcurve A B C (v 1 0) (v 1 1)) /\
  (qchain A B C v (SUC j) =
     Pand (qchain A B C v j)
          (qstep A B (v 1 0) (v 1 1) (v (SUC j) 0) (v (SUC j) 1)
                 (v (SUC j) 2) (v (SUC(SUC j)) 0) (v (SUC(SUC j)) 1)))`;;

(* (z 0 + 1)...(z 0 + n) and t^n as terms.                                 *)

let pprod = define
 `(pprod 0 = Pconst(&1)) /\
  (pprod (SUC n) = Pmul (Padd (Pvar 0) (Pconst(&(SUC n)))) (pprod n))`;;

let ppow = define
 `(ppow t 0 = Pconst(&1)) /\
  (ppow t (SUC n) = Pmul t (ppow t n))`;;

(* ------------------------------------------------------------------------- *)
(* The numbering of the variables of several chains: chain q has variables   *)
(* pidx q i s for point i, offsets s = 0, 1 for the coordinates and 2 for    *)
(* the slope (as in shl_fm of shlapentokh.ml).                               *)
(* ------------------------------------------------------------------------- *)

let pidx = new_definition
 `pidx q j s = NUMPAIR q (NUMPAIR j s)`;;

(* ------------------------------------------------------------------------- *)
(* Chord and tangent steps and chains of multiples.                          *)
(* ------------------------------------------------------------------------- *)

let SFC_PEV_CARRIER = prove
 (`!k:A ring t z.
        (!i. z i IN ring_carrier k) ==> pev k t z IN ring_carrier k`,
  GEN_TAC THEN MATCH_MP_TAC ptm_INDUCT THEN
  SIMP_TAC[pev; RING_OF_INT; RING_ADD; RING_SUB; RING_MUL]);;

let QCURVE = prove
 (`!k:A ring A B C x y z.
        number_field k /\ (!i. z i IN ring_carrier k)
        ==> (psem k (qcurve A B C x y) z <=>
             ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                     (SOME(z x,z y)))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t; `z:num->A`]
                        SFC_PEV_CARRIER)) [`A:ptm`; `B:ptm`; `C:ptm`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[qcurve; psem; pev; ec_curve] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = a' /\ (b:A) = b' ==> (a = b <=> a' = b')`) THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: doubling in characteristic 0, the quotient as the       *)
(* unique solution, and ec_add for a1 = a3 = 0 given the slope.             *)
(* ------------------------------------------------------------------------- *)

let PCHAIN_DOUBLE_EQ_0 = prove
 (`!k:A ring y.
        number_field k /\ y IN ring_carrier k
        ==> (ring_add k y y = ring_0 k <=> y = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_add k y y = ring_mul k (ring_of_int k (&2)) (y:A)`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
    NUMBER_FIELD_IMP_FIELD; RING_OF_INT; NF_RING_OF_INT_EQ_0]);;

let SFC_EC_ADD = prove
 (`!k:A ring a b c X Y x y l.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        X IN ring_carrier k /\ Y IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ l IN ring_carrier k /\
        (~(ring_sub k x X = ring_0 k) /\
         ring_mul k l (ring_sub k x X) = ring_sub k y Y \/
         x = X /\ y = Y /\ ~(Y = ring_0 k) /\
         ring_mul k l (ring_add k Y Y) =
         ring_add k (ring_add k (ring_mul k (ring_of_int k (&3))
                                            (ring_mul k X X))
                                (ring_mul k (ring_mul k (ring_of_int k (&2))
                                                        a) X))
                    b)
        ==> ec_add(k,ring_0 k,a,ring_0 k,b,c) (SOME(X,Y)) (SOME(x,y)) =
            SOME(ring_sub k (ring_sub k (ring_sub k (ring_mul k l l) a) X) x,
                 ring_sub k
                  (ring_mul k l
                    (ring_sub k X
                      (ring_sub k (ring_sub k (ring_sub k (ring_mul k l l) a)
                                              X) x)))
                  Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THENL
   [SUBGOAL_THEN `~(x:A = X)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_sub k x X = ring_0 (k:A ring))` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_add] THEN
    SUBGOAL_THEN `ring_div k (ring_sub k y Y) (ring_sub k x X) = (l:A)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_SUB]; ALL_TAC];
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `~(ring_add k Y Y = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PCHAIN_DOUBLE_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    SUBGOAL_THEN
     `ring_add k Y (ring_add k Y (ring_add k (ring_mul k (ring_0 k) X)
                                             (ring_0 k))) =
      ring_add k Y (Y:A) /\
      ring_add k (ring_mul k (ring_of_num k 2) Y)
                 (ring_add k (ring_mul k (ring_0 k) X) (ring_0 k)) =
      ring_add k Y Y`
    (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div k
       (ring_sub k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k X 2))
           (ring_add k
             (ring_mul k (ring_of_num k 2) (ring_mul k a X)) b))
         (ring_mul k (ring_0 k) Y))
       (ring_add k Y Y) = (l:A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC];
      ALL_TAC]] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The step formula.                                                         *)
(* ------------------------------------------------------------------------- *)

let QSTEP_SOUND = prove
 (`!k:A ring A B C X Y x y l x' y' z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        psem k (qstep A B X Y x y l x' y') z
        ==> ec_add(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                  (SOME(z X,z Y)) (SOME(z x,z y)) = SOME(z x',z y')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qstep; psem; pev] THEN
  ASM_SMT_TAC[SFC_EC_ADD; SFC_PEV_CARRIER]);;

(* For two points on the curve whose sum is finite, qslope is the slope:    *)
(* if x = X then y = Y (y = -Y would give NONE), so Y + Y <> 0.             *)

let SFC_SLOPE = prove
 (`!k:A ring a b c X Y x y.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(X,Y)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(ec_add(k,ring_0 k,a,ring_0 k,b,c) (SOME(X,Y)) (SOME(x,y)) = NONE)
        ==> ~(ring_sub k x X = ring_0 k) /\
            ring_mul k (qslope k a b X Y x y) (ring_sub k x X) =
            ring_sub k y Y \/
            x = X /\ y = Y /\ ~(Y = ring_0 k) /\
            ring_mul k (qslope k a b X Y x y) (ring_add k Y Y) =
            ring_add k (ring_add k (ring_mul k (ring_of_int k (&3))
                                               (ring_mul k X X))
                                   (ring_mul k (ring_mul k
                                                 (ring_of_int k (&2)) a) X))
                       b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_ADD_EQ_NONE; ec_curve] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[qslope] THEN ASM_CASES_TAC `x:A = X` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISJ2_TAC THEN REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    SUBGOAL_THEN
     `ring_add k Y (ring_add k y (ring_add k (ring_mul k (ring_0 k) X)
                                             (ring_0 k))) =
      ring_add k Y (y:A)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k y Y) (ring_add k Y y) = ring_0 (k:A ring)`
    MP_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(ring_add k Y Y = ring_0 (k:A ring))` THEN
      ASM_SIMP_TAC[PCHAIN_DOUBLE_EQ_0];
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_CARRIER_TAC];
    ASM_SMT_TAC[RING_SUB_EQ_0; FIELD_DIV_RMUL; RING_SUB]]);;

let QSTEP_COMPLETE = prove
 (`!k:A ring A B C X Y x y l x' y' z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                (SOME(z X,z Y)) /\
        ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                (SOME(z x,z y)) /\
        ec_add(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
              (SOME(z X,z Y)) (SOME(z x,z y)) = SOME(z x',z y') /\
        z l = qslope k (pev k A z) (pev k B z) (z X) (z Y) (z x) (z y)
        ==> psem k (qstep A B X Y x y l x' y') z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t; `z:num->A`]
                        SFC_PEV_CARRIER)) [`A:ptm`; `B:ptm`; `C:ptm`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pev k A z:A`; `pev k B z:A`; `pev k C z:A`;
                 `(z:num->A) X`; `(z:num->A) Y`; `(z:num->A) x`;
                 `(z:num->A) y`] SFC_SLOPE) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  UNDISCH_THEN
   `(z:num->A) l = qslope k (pev k A z) (pev k B z) (z X) (z Y) (z x) (z y)`
   (SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pev k A z:A`; `pev k B z:A`; `pev k C z:A`;
                 `(z:num->A) X`; `(z:num->A) Y`; `(z:num->A) x`;
                 `(z:num->A) y`; `(z:num->A) l`] SFC_EC_ADD) THEN
  ASM_SIMP_TAC[option_INJ; PAIR_EQ; qstep; psem; pev]);;

(* ------------------------------------------------------------------------- *)
(* Chains of multiples.                                                      *)
(* ------------------------------------------------------------------------- *)

let PCHAIN_GROUP_POW_1 = prove
 (`!G x:A. group_pow G x 1 = group_mul G x (group_id G)`,
  REWRITE_TAC[num_CONV `1`; group_pow]);;

let PCHAIN_LE_SUC = prove
 (`!P n. (!i. 1 <= i /\ i <= SUC n ==> P i) <=>
         (!i. 1 <= i /\ i <= n ==> P i) /\ P(SUC n)`,
  MESON_TAC[LE; LE_REFL; ARITH_RULE `!n. 1 <= SUC n`]);;

let QCHAIN_SOUND = prove
 (`!k:A ring A B C v j z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        psem k (qchain A B C v j) z
        ==> ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                    (SOME(z(v 1 0),z(v 1 1))) /\
            !i. 1 <= i /\ i <= SUC j
                ==> group_pow (ec_group(k,ring_0 k,pev k A z,ring_0 k,
                                        pev k B z,pev k C z))
                              (SOME(z(v 1 0),z(v 1 1))) i =
                    SOME(z(v i 0),z(v i 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q ==> r ==> s`] THEN
  STRIP_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[qchain; QCURVE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= i /\ i <= SUC 0 <=> i = 1`;
      PCHAIN_GROUP_POW_1; ec_add; EC_GROUP;
        NUMBER_FIELD_IMP_FIELD; RING_0; SFC_PEV_CARRIER];
    REWRITE_TAC[qchain; psem] THEN ASM_SMT_TAC[group_pow;
      QSTEP_SOUND; EC_GROUP; NUMBER_FIELD_IMP_FIELD; RING_0;
        SFC_PEV_CARRIER]]);;

let QCHAIN_COMPLETE = prove
 (`!k:A ring A B C v j z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        ~(ec_disc(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z) =
          ring_0 k) /\
        ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                (SOME(z(v 1 0),z(v 1 1))) /\
        (!i. 1 <= i /\ i <= SUC j
             ==> group_pow (ec_group(k,ring_0 k,pev k A z,ring_0 k,
                                     pev k B z,pev k C z))
                           (SOME(z(v 1 0),z(v 1 1))) i =
                 SOME(z(v i 0),z(v i 1)) /\
                 z(v i 2) = qslope k (pev k A z) (pev k B z)
                                   (z(v 1 0)) (z(v 1 1))
                                   (z(v i 0)) (z(v i 1)))
        ==> psem k (qchain A B C v j) z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r /\ s /\ t ==> u <=>
                    p /\ q /\ r /\ s ==> t ==> u`] THEN
  STRIP_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[qchain; QCURVE];
    ONCE_REWRITE_TAC[PCHAIN_LE_SUC] THEN REWRITE_TAC[qchain; psem] THEN
    ASM_SMT_TAC[group_pow; QSTEP_COMPLETE; GROUP_POW; IN;
      EC_GROUP_CURVE; NUMBER_FIELD_IMP_FIELD; RING_0; SFC_PEV_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The values of the terms pprod and ppow; solving v u = w in a field;       *)
(* points that ec_map takes to finite points.                                *)
(* ------------------------------------------------------------------------- *)

let PEV_PPROD = prove
 (`!k:A ring n z.
        z 0 IN ring_carrier k
        ==> pev k (pprod n) z =
            ring_product k (1..n) (\j. ring_add k (z 0) (ring_of_num k j))`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[pprod; pev;
    RING_PRODUCT_CLAUSES_NUMSEG_ALT; RING_OF_INT_1; RING_ADD;
    RING_OF_NUM; RING_OF_INT_OF_NUM]);;

let PEV_PPOW = prove
 (`!k:A ring t n z. pev k (ppow t n) z = ring_pow k (pev k t z) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ppow; pev; ring_pow; RING_OF_INT_1]);;

let POONEN_FIELD_SOLVE_R = prove
 (`!k u v w:A.
        field k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
        w IN ring_carrier k /\ ~(u = ring_0 k) /\ ring_mul k v u = w
        ==> v = ring_div k w u`,
  FIELD_TAC);;

let POONEN_EC_MAP_SOME = prove
 (`!(h:A->B) P t u.
        ec_map h P = SOME(t,u) ==> ?x y. P = SOME(x,y) /\ h x = t /\ h y = u`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of shifted numerals, the decoding of pidx, and points other      *)
(* than O.                                                                   *)
(* ------------------------------------------------------------------------- *)

let POONEN_PRODUCT_NUM = prove
 (`!k:A ring M n.
        ring_product k (1..n)
          (\j. ring_add k (ring_of_num k M) (ring_of_num k j)) =
        ring_of_num k (nproduct(1..n) (\j. M + j))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[RING_PRODUCT_CLAUSES_NUMSEG_ALT; NPRODUCT_CLAUSES_NUMSEG;
    RING_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_MUL;
    RING_OF_NUM_ADD]);;

let PIDX_DECODE = prove
 (`!q j s. NUMFST(pidx q j s) = q /\ NUMFST(NUMSND(pidx q j s)) = j /\
           NUMSND(NUMSND(pidx q j s)) = s /\ ~(pidx q j s = 0)`,
  ASM_SMT_TAC[pidx; NUMPAIR_DEST; NUMPAIR; EXP_EQ_0]);;

let POONEN_OPTION_SOME = prove
 (`!Q:(A#B)option. ~(Q = NONE) ==> ?x y. Q = SOME(x,y)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* B^2 n^2 as the square of a natural number in k.                           *)
(* ------------------------------------------------------------------------- *)

let POONEN_SQUARE_NUM = prove
 (`!k:A ring B n.
        ring_mul k (ring_of_num k (B EXP 2)) (ring_pow k (ring_of_int k n) 2) =
        ring_of_num k ((B * num_of_int(abs n)) EXP 2)`,
  ASM_SMT_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_POW; RING_OF_INT_MUL;
    INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_POW2_ABS]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_poonen_iface;;
type_invention_error := ellport_poonen_tie;;

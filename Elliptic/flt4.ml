(* ========================================================================= *)
(* The curve y^2 = x^3 - 4x of Fermat's Last Theorem for exponent 4: its     *)
(* group of rational points is finitely generated (Mordell), equals          *)
(* C[2] + 2 C(Q) by the 2-isogeny descent, so is finite, and has no points   *)
(* of order 4 or of odd order (the latter by Nagell-Lutz). So every point    *)
(* is 2-torsion (FLT4_CURVE_EXPONENT_TWO), while a solution of               *)
(* x^4 + y^4 = z^2 with x y <> 0 would give a point with y <> 0.             *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 32 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_flt4_iface = !the_interface;;
let ellport_flt4_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finiteness of a f.g. Abelian group G = s + 2G, s finite and torsion.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_DOUBLING_NO_INTEGER_EPIMORPHISM = prove
 (`!G (s:A->bool).
        s SUBSET group_carrier G /\
        (!u. u IN s ==> ?n. ~(n = 0) /\ group_pow G u n = group_id G) /\
        (!x. x IN group_carrier G
             ==> ?u v. u IN s /\ v IN group_carrier G /\
                       x = group_mul G u (group_mul G v v))
        ==> ~(?h. group_epimorphism (G,integer_group) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NOT_EXISTS_THM; group_epimorphism] THEN
  X_GEN_TAC `h:A->int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&1:int` o MATCH_MP (SET_RULE
   `IMAGE (f:A->int) s = t ==> !y. y IN t ==> ?x. x IN s /\ f x = y`)) THEN
  REWRITE_TAC[INTEGER_GROUP; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->int) u = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; group_homomorphism;
     GROUP_POW_INTEGER_GROUP; INTEGER_GROUP; INT_ENTIRE];
    ALL_TAC] THEN
  UNDISCH_TAC `(h:A->int) x = &1` THEN ASM_SIMP_TAC[MATCH_MP
    GROUP_HOMOMORPHISM_MUL (ASSUME `group_homomorphism (G,integer_group)
    (h:A->int)`); GROUP_MUL; INTEGER_GROUP] THEN
  MESON_TAC[INT_ARITH `!y:int. y <= &0 \/ &1 <= y`;
    INT_ARITH `!y:int. (y <= &0 \/ &1 <= y) ==> ~(&0 + (y + y) = &1)`]);;

let GROUP_FG_DOUBLING_FINITE = prove
 (`!G (s:A->bool).
   abelian_group G /\ finitely_generated_group G /\
   FINITE s /\ s SUBSET group_carrier G /\
   (!u. u IN s ==> ?n. ~(n = 0) /\ group_pow G u n = group_id G) /\
   (!x. x IN group_carrier G
        ==> ?u v. u IN s /\ v IN group_carrier G /\
                  x = group_mul G u (group_mul G v v))
   ==> FINITE(group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL
    FINITELY_GENERATED_ABELIAN_GROUP_AS_PRODUCT_OF_INTEGER_MOD_GROUPS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  SIMP_TAC[FINITE_PRODUCT_GROUP; FINITE_INTEGER_MOD_GROUP; FINITE_RESTRICT;
    FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GROUP_DOUBLING_NO_INTEGER_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f:A->num->int` o
    REWRITE_RULE[isomorphic_group]) THEN
  EXISTS_TAC `(\x:num->int. x i) o (f:A->num->int)` THEN
  ASM_SMT_TAC[GROUP_EPIMORPHISM_COMPOSE; GROUP_ISOMORPHISM_IMP_EPIMORPHISM;
    GROUP_EPIMORPHISM_PRODUCT_PROJECTION; INTEGER_MOD_GROUP_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Exponent 2 from torsion, x^4 = 1 ==> x^2 = 1 and no odd-order elements.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_EXPONENT_TWO_LEMMA = prove
 (`!G:A group.
   (!x. x IN group_carrier G
        ==> ?n. ~(n = 0) /\ group_pow G x n = group_id G) /\
   (!x. x IN group_carrier G /\ group_pow G x 4 = group_id G
        ==> group_pow G x 2 = group_id G) /\
   (!x n. x IN group_carrier G /\ ODD n /\ group_pow G x n = group_id G
          ==> x = group_id G)
   ==> !x. x IN group_carrier G ==> group_pow G x 2 = group_id G`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x:A. x IN group_carrier G /\ ~(n = 0) /\ group_pow G x n = group_id G
            ==> group_pow G x 2 = group_id G`
   (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `ODD n` THENL
   [ASM_MESON_TAC[GROUP_POW_ID]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_ODD]) THEN
  REWRITE_TAC[EVEN_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  ASM_SMT_TAC[GROUP_POW; GROUP_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* Basic facts about C and Cbar, and the 2-isogeny theorems instantiated     *)
(* with f = Q, a = 0, b = -4 (so that Cbar has a = 0, b = 16).               *)
(* ------------------------------------------------------------------------- *)

let FLT4_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&4),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - &4 * x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&16,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &16 * x)`,
  REWRITE_TAC[ec_curve; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
              IN_RATIONAL_FIELD] THEN
  ASM_SMT_TAC[]);;

let FLT4_CURVE_GROUP = prove
 (`abelian_group(ec_group(rational_field,&0,&0,&0,--(&4),&0)) /\
   group_carrier(ec_group(rational_field,&0,&0,&0,--(&4),&0)) =
   ec_curve(rational_field,&0,&0,&0,--(&4),&0) /\
   group_id(ec_group(rational_field,&0,&0,&0,--(&4),&0)) = NONE /\
   group_inv(ec_group(rational_field,&0,&0,&0,--(&4),&0)) =
   ec_neg(rational_field,&0,&0,&0,--(&4),&0) /\
   group_mul(ec_group(rational_field,&0,&0,&0,--(&4),&0)) =
   ec_add(rational_field,&0,&0,&0,--(&4),&0)`,
  MATCH_MP_TAC EC_RATIONAL_GROUP THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; ec_disc; ec_b2; ec_b4; ec_b6;
    ec_b8; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FLT4_CURVE_ADD = prove
 (`(!p q. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
          ec_curve(rational_field,&0,&0,&0,--(&4),&0) q
          ==> ec_curve(rational_field,&0,&0,&0,--(&4),&0)
               (ec_add(rational_field,&0,&0,&0,--(&4),&0) p q)) /\
   (!p q. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
          ec_curve(rational_field,&0,&0,&0,--(&4),&0) q
          ==> ec_add(rational_field,&0,&0,&0,--(&4),&0) p q =
              ec_add(rational_field,&0,&0,&0,--(&4),&0) q p) /\
   (!p q r. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
            ec_curve(rational_field,&0,&0,&0,--(&4),&0) q /\
            ec_curve(rational_field,&0,&0,&0,--(&4),&0) r
            ==> ec_add(rational_field,&0,&0,&0,--(&4),&0) p
                 (ec_add(rational_field,&0,&0,&0,--(&4),&0) q r) =
                ec_add(rational_field,&0,&0,&0,--(&4),&0)
                 (ec_add(rational_field,&0,&0,&0,--(&4),&0) p q) r)`,
  MP_TAC(ISPEC `ec_group(rational_field,&0,&0,&0,--(&4),&0)`
    GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPEC `ec_group(rational_field,&0,&0,&0,--(&4),&0)` GROUP_MUL) THEN
  MP_TAC(CONJUNCT1 FLT4_CURVE_GROUP) THEN REWRITE_TAC[abelian_group] THEN
  REWRITE_TAC[FLT4_CURVE_GROUP; IN] THEN SIMP_TAC[]);;

let FLT4_CURVE_ISOG2_HYPS = prove
 (`field rational_field /\
   ~(ring_of_num rational_field 2 = ring_0 rational_field) /\
   &0 IN ring_carrier rational_field /\
   --(&4) IN ring_carrier rational_field /\
   ~(--(&4) = ring_0 rational_field) /\
   ~(ring_sub rational_field (ring_pow rational_field (&0) 2)
      (ring_mul rational_field (ring_of_num rational_field 4) (--(&4))) =
     ring_0 rational_field) /\
   ring_neg rational_field
    (ring_mul rational_field (ring_of_num rational_field 2) (&0)) = &0 /\
   ring_sub rational_field (ring_pow rational_field (&0) 2)
    (ring_mul rational_field (ring_of_num rational_field 4) (--(&4))) = &16`,
  REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_NUM;
              RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FLT4_CURVE_ISOG2 = prove
 (`(!p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p
        ==> ec_curve(rational_field,&0,&0,&0,&16,&0)
             (ec_isog2 rational_field (&0,--(&4)) p) /\
            ec_isog2_dual rational_field (&0,--(&4))
             (ec_isog2 rational_field (&0,--(&4)) p) =
            ec_add(rational_field,&0,&0,&0,--(&4),&0) p p) /\
   (!p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p
        ==> rational(ec_isog2_alpha rational_field (&0,--(&4)) p) /\
            ~(ec_isog2_alpha rational_field (&0,--(&4)) p = &0)) /\
   (!p q. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
          ec_curve(rational_field,&0,&0,&0,--(&4),&0) q
          ==> ?w. rational w /\
                  ec_isog2_alpha rational_field (&0,--(&4))
                   (ec_add(rational_field,&0,&0,&0,--(&4),&0) p q) *
                  (ec_isog2_alpha rational_field (&0,--(&4)) p *
                   ec_isog2_alpha rational_field (&0,--(&4)) q) =
                  w pow 2)`,
  ASM_SMT_TAC[FLT4_CURVE_ISOG2_HYPS; EC_ISOG2_CURVE; EC_ISOG2_DUAL_ISOG2;
    EC_ISOG2_ALPHA_NONZERO; EC_ISOG2_ALPHA_MUL; RATIONAL_FIELD_CLAUSES;
    RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD]);;

let FLT4_CURVE_DUAL_IMAGE = prove
 (`!r. ec_curve(rational_field,&0,&0,&0,--(&4),&0) r
       ==> ((?q. ec_curve(rational_field,&0,&0,&0,&16,&0) q /\
                 ec_isog2_dual rational_field (&0,--(&4)) q = r) <=>
            ?w. rational w /\
                ec_isog2_alpha rational_field (&0,--(&4)) r = w pow 2)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `NONE:(real#real)option` THEN
      REWRITE_TAC[ec_curve; ec_isog2_dual; o_THM; ec_isog2; ec_cov_point];
      ASM_SMT_TAC[RATIONAL_NUM]];
    ASM_SMT_TAC[FLT4_CURVE_ISOG2_HYPS; EC_ISOG2_DUAL_IMAGE;
      RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD]]);;

let FLT4_CURVE_IMAGE = prove
 (`!q. ec_curve(rational_field,&0,&0,&0,&16,&0) q
       ==> ((?p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
                 ec_isog2 rational_field (&0,--(&4)) p = q) <=>
            ?w. rational w /\
                ec_isog2_alpha rational_field (&0,&16) q = w pow 2)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES; ec_curve; ec_isog2;
    RATIONAL_NUM; FLT4_CURVE_ISOG2_HYPS; EC_ISOG2_IMAGE; RATIONAL_FIELD_OPS;
    IN_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: 2 and r^4 - 4 are not squares, the 2-adic descent for         *)
(* k^2 = 2 m^4 + 8 n^4, rationals with integral squares, divisors of 16      *)
(* and of -4.                                                                *)
(* ------------------------------------------------------------------------- *)

let FLT4_INT_SQUARE_NE_2 = prove
 (`!w:int. ~(w pow 2 = &2)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`2`; `&2:int`; `w:int`] INT_PRIME_DIVPOW) THEN
  ASM_REWRITE_TAC[INT_PRIME_2; INT_DIVIDES_REFL] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int` SUBST_ALL_TAC) THEN
  MP_TAC(SPEC `&2:int` INT_DIVIDES_ONE) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[int_divides] THEN
  EXISTS_TAC `(v:int) pow 2` THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let FLT4_INT_QUARTIC = prove
 (`!r v:int. ~(r pow 4 - v pow 2 = &4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 divides (r pow 2 - v:int)` MP_TAC THENL
   [MP_TAC(ISPECL [`&2:int`; `r pow 2 - v:int`; `r pow 2 + v:int`]
      INT_PRIME_DIVPROD) THEN
    REWRITE_TAC[INT_PRIME_2; int_divides] THEN ANTS_TAC THENL
     [EXISTS_TAC `&2:int` THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
      STRIP_TAC THENL
       [EXISTS_TAC `x:int`; EXISTS_TAC `x - v:int`] THEN
      ASM_INT_ARITH_TAC];
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `a:int`)] THEN
  SUBGOAL_THEN `(a:int) * (a + v) = &1` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`r pow 4 - v pow 2 = &4:int`; `r pow 2 - v = &2 * a:int`] THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[INT_MUL_EQ_1] THEN STRIP_TAC] THEN
  ASM_SMT_TAC[FLT4_INT_SQUARE_NE_2; INT_LE_POW_2]);;

let FLT4_INT_EVEN_POW = prove
 (`!n x y:int. x pow n = &2 * y ==> ?z. x = &2 * z`,
  MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME_2; int_divides]);;

let FLT4_INT_DESCENT = prove
 (`!m n k:int. coprime(m,n) ==> ~(k pow 2 = &2 * m pow 4 + &8 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun (e,x,y,z) ->
    MP_TAC(SPECL [e; x; y] FLT4_INT_EVEN_POW) THEN
    ANTS_TAC THENL [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN z SUBST_ALL_TAC))
   [`2`,`k:int`,`(m:int) pow 4 + &4 * n pow 4`,`k1:int`;
    `4`,`m:int`,`(k1:int) pow 2 - &2 * n pow 4`,`m1:int`;
    `2`,`k1:int`,`&4 * (m1:int) pow 4 + n pow 4`,`k2:int`;
    `4`,`n:int`,`(k2:int) pow 2 - &2 * m1 pow 4`,`n1:int`] THEN
  ASM_SMT_TAC[INT_COPRIME; INT_DIVIDES_ONE; int_divides]);;

let FLT4_RATIONAL_SQUARE_NE_2 = prove
 (`!w. rational w ==> ~(w pow 2 = &2)`,
  ASM_SMT_TAC[RATIONAL_SQUARE_INTEGER; INTEGER_CLOSED; REAL_OF_INT_OF_REAL;
    int_pow_th; int_eq; FLT4_INT_SQUARE_NE_2]);;

let FLT4_INTEGER_QUARTIC = prove
 (`!r v. integer r /\ integer v ==> ~(r pow 4 - v pow 2 = &4)`,
  ASM_SMT_TAC[REAL_OF_INT_OF_REAL; int_pow_th; int_sub_th; int_of_num_th;
    int_eq; FLT4_INT_QUARTIC]);;

let FLT4_INT_DIVISOR_ABS = prove
 (`!d:int N. d divides &N /\ ~(N = 0)
             ==> ?n. abs d = &n /\ n <= N /\ n divides N`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(abs d)` THEN
  ASM_SMT_TAC[num_divides; INT_DIVIDES_LABS; INT_DIVIDES_LE]);;

let FLT4_INT_DIVIDES_16 = prove
 (`!d:int. d divides &16 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &4 \/ d = &8 \/ d = &16`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `16`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:int = &n` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `n divides 16` THEN UNDISCH_TAC `n <= 16` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) <= 16 <=> n < 17`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FLT4_INT_DIVIDES_4 = prove
 (`!d:int. d divides --(&4) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &2 \/ d = --(&2) \/
               d = &4 \/ d = --(&4)`,
  REWRITE_TAC[INT_DIVIDES_RNEG] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `4`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `n = 1 \/ n = 2 \/ n = 4` MP_TAC THENL
   [UNDISCH_TAC `n divides 4` THEN UNDISCH_TAC `n <= 4` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 4 <=> n < 5`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC]);;

let FLT4_SQUARE_CLASS = prove
 (`!a p t d w1 w2 w3.
        a * (p * t) = w1 pow 2 /\ p * d = w2 pow 2 /\ t * d = w3 pow 2 /\
        ~(p = &0) /\ ~(t = &0) /\ ~(d = &0)
        ==> a = (w1 * d / (w2 * w3)) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w2 = &0) /\ ~(w3 = &0)` MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The 2-torsion points represent all classes of alpha, x = 2 u^2 is         *)
(* impossible on Cbar, and the x-coordinate of a double on C.                *)
(* ------------------------------------------------------------------------- *)

let FLT4_CURVE_TORSION_CLASS = prove
 (`!d:int. d divides --(&4) /\ ~(d = &0)
           ==> ?t w. (t = NONE \/ t = SOME(&0,&0) \/ t = SOME(&2,&0) \/
                      t = SOME(--(&2),&0)) /\
                     ec_curve(rational_field,&0,&0,&0,--(&4),&0) t /\
                     ec_add(rational_field,&0,&0,&0,--(&4),&0) t t = NONE /\
                     rational w /\
                     ec_isog2_alpha rational_field (&0,--(&4)) t *
                     real_of_int d = w pow 2`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FLT4_INT_DIVIDES_4) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`];
    MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&2`];
    MAP_EVERY EXISTS_TAC [`SOME(&2:real,&0:real)`; `&2`];
    MAP_EVERY EXISTS_TAC [`SOME(--(&2):real,&0:real)`; `&2`];
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&2`];
    MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&4`]] THEN
  REWRITE_TAC[FLT4_CURVE_CLAUSES; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
              EC_ADD_EQ_NONE; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES;
              int_of_num_th; int_neg_th; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FLT4_CURVE_BAR_DESCENT = prove
 (`!x y u. rational y /\ rational u /\ ~(x = &0) /\
           y pow 2 = x pow 3 + &16 * x
           ==> ~(x = &2 * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(MATCH_MP RATIONAL_COPRIME_FRAC (ASSUME `rational u`)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `~(real_of_int m = &0) /\ ~(real_of_int n = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[int_eq];
    ALL_TAC] THEN
  ABBREV_TAC `k = y * real_of_int n pow 3 / (&2 * real_of_int m)` THEN
  SUBGOAL_THEN
   `k pow 2 = &2 * real_of_int m pow 4 + &8 * real_of_int n pow 4`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    UNDISCH_TAC `y pow 2 =
      (&2 * (real_of_int m / real_of_int n) pow 2) pow 3 +
      &16 * &2 * (real_of_int m / real_of_int n) pow 2` THEN
    MAP_EVERY UNDISCH_TAC
     [`~(real_of_int m = &0)`; `~(real_of_int n = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `integer k` MP_TAC THENL
   [ASM_SMT_TAC[RATIONAL_SQUARE_INTEGER; INTEGER_CLOSED; INTEGER_REAL_OF_INT;
     RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
    DISCH_THEN(MP_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
  ASM_SMT_TAC[FLT4_INT_DESCENT; int_eq; int_pow_th; int_add_th; int_mul_th;
    int_of_num_th]);;

let FLT4_CURVE_DOUBLE_X = prove
 (`!u v x y.
        ec_curve(rational_field,&0,&0,&0,--(&4),&0) (SOME(u,v)) /\
        ec_add(rational_field,&0,&0,&0,--(&4),&0) (SOME(u,v)) (SOME(u,v)) =
        SOME(x,y)
        ==> ~(v = &0) /\ x = ((u pow 2 + &4) / (&2 * v)) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FLT4_CURVE_CLAUSES; ec_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; REAL_MUL_LZERO;
              REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_SUB_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `~(v = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]] THEN
  UNDISCH_TAC `~(v = &0)` THEN UNDISCH_TAC `v pow 2 = u pow 3 - &4 * u` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The main results.                                                         *)
(* ------------------------------------------------------------------------- *)

let FLT4_CURVE_DUAL_COVER = prove
 (`!p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p
    ==> ?t q. (t = NONE \/ t = SOME(&0,&0) \/ t = SOME(&2,&0) \/
               t = SOME(--(&2),&0)) /\
              ec_curve(rational_field,&0,&0,&0,&16,&0) q /\
              p = ec_add(rational_field,&0,&0,&0,--(&4),&0) t
                    (ec_isog2_dual rational_field (&0,--(&4)) q)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&0:int`; `--(&4):int`; `p:(real#real)option`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:int` FLT4_CURVE_TORSION_CLASS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:(real#real)option` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?w2. rational w2 /\
         ec_isog2_alpha rational_field (&0,--(&4))
          (ec_add(rational_field,&0,&0,&0,--(&4),&0) p t) = w2 pow 2`
  MP_TAC THENL
   [MP_TAC(SPEC `p:(real#real)option`
      (CONJUNCT1(CONJUNCT2 FLT4_CURVE_ISOG2))) THEN
    MP_TAC(SPEC `t:(real#real)option`
      (CONJUNCT1(CONJUNCT2 FLT4_CURVE_ISOG2))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`p:(real#real)option`; `t:(real#real)option`]
      (CONJUNCT2(CONJUNCT2 FLT4_CURVE_ISOG2))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w1 * real_of_int d / (w * w')` THEN
    ASM_SMT_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT; FLT4_SQUARE_CLASS];
    ALL_TAC] THEN
  ASM_SMT_TAC[FLT4_CURVE_DUAL_IMAGE; FLT4_CURVE_ADD; ec_add]);;

let FLT4_CURVE_ISOG2_ONTO = prove
 (`!q. ec_curve(rational_field,&0,&0,&0,&16,&0) q
    ==> ?p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
            ec_isog2 rational_field (&0,--(&4)) p = q`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FLT4_CURVE_IMAGE] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`q:(real#real)option`,`q:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES; CONJUNCT1 ec_curve] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RATIONAL_NUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [EXISTS_TAC `&4` THEN REWRITE_TAC[RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&16:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FLT4_CURVE_CLAUSES]) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &16`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    ASM_SMT_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` FLT4_INT_DIVIDES_16) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`] FLT4_CURVE_BAR_DESCENT);
    EXISTS_TAC `w / &2`;
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &4`] FLT4_CURVE_BAR_DESCENT);
    EXISTS_TAC `w / &4`] THEN
  ASM_SMT_TAC[RATIONAL_CLOSED]);;

let FLT4_CURVE_NO_FOUR_TORSION = prove
 (`!p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p /\
    ec_add(rational_field,&0,&0,&0,--(&4),&0)
     (ec_add(rational_field,&0,&0,&0,--(&4),&0) p p)
     (ec_add(rational_field,&0,&0,&0,--(&4),&0) p p) = NONE
    ==> ec_add(rational_field,&0,&0,&0,--(&4),&0) p p = NONE`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,&0,&0,--(&4),&0)
                 (ec_add(rational_field,&0,&0,&0,--(&4),&0) p p)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CONJUNCT1 FLT4_CURVE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. rational w /\
        ec_isog2_alpha rational_field (&0,--(&4))
         (ec_add(rational_field,&0,&0,&0,--(&4),&0) p p) = w pow 2`
  MP_TAC THENL
   [ASM_SMT_TAC[FLT4_CURVE_DUAL_IMAGE; FLT4_CURVE_ISOG2];
    ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`ec_add(rational_field,&0,&0,&0,--(&4),&0) p p`,
           `r:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[EC_ADD_EQ_NONE; FLT4_CURVE_CLAUSES; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `y = &0` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x = &0 \/ x = &2 \/ x = --(&2)` MP_TAC THENL
   [UNDISCH_TAC `&0 pow 2 = x pow 3 - &4 * x` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SMT_TAC[FLT4_RATIONAL_SQUARE_NE_2; REAL_LE_POW_2]);;

let FLT4_CURVE_INTEGRAL_DOUBLE = prove
 (`!x y q. ec_curve(rational_field,&0,&0,&0,--(&4),&0) q /\
        ec_add(rational_field,&0,&0,&0,--(&4),&0) q q = SOME(x,y) /\
        integer x /\ integer y
        ==> y = &0`,
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_add;
    option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`SOME(u:real,v:real)`; `SOME(u:real,v:real)`]
    (CONJUNCT1 FLT4_CURVE_ADD)) THEN
  ASM_REWRITE_TAC[FLT4_CURVE_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FLT4_CURVE_DOUBLE_X) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = (u pow 2 + &4) / (&2 * v)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational s` ASSUME_TAC THENL
   [ASM_SMT_TAC[FLT4_CURVE_CLAUSES; RATIONAL_CLOSED];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_CASES_TAC `s = &0` THENL
   [UNDISCH_TAC `y pow 2 = (s pow 2) pow 3 - &4 * s pow 2` THEN
    ASM_SIMP_TAC[] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y / s) pow 2 = s pow 4 - &4` ASSUME_TAC THENL
   [UNDISCH_TAC `y pow 2 = (s pow 2) pow 3 - &4 * s pow 2` THEN
    UNDISCH_TAC `~(s = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `integer(y / s)` ASSUME_TAC THENL
   [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; INTEGER_CLOSED; RATIONAL_SQUARE_INTEGER];
    ALL_TAC] THEN
  ASM_SMT_TAC[FLT4_INTEGER_QUARTIC; RATIONAL_SQUARE_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* E(Q) = C[2] for C : y^2 = x^3 - 4x.                                       *)
(* ------------------------------------------------------------------------- *)

let FLT4_CURVE_HALVING = prove
 (`!p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p
       ==> ?t q. (t = NONE \/ t = SOME(&0,&0) \/ t = SOME(&2,&0) \/
                  t = SOME(--(&2),&0)) /\
                 ec_curve(rational_field,&0,&0,&0,--(&4),&0) q /\
                 p = ec_add(rational_field,&0,&0,&0,--(&4),&0) t
                      (ec_add(rational_field,&0,&0,&0,--(&4),&0) q q)`,
  ASM_SMT_TAC[FLT4_CURVE_DUAL_COVER; FLT4_CURVE_ISOG2_ONTO;
    FLT4_CURVE_ISOG2]);;

let FLT4_CURVE_FINITE = prove
 (`FINITE(group_carrier(ec_group(rational_field,&0,&0,&0,--(&4),&0)))`,
  MATCH_MP_TAC GROUP_FG_DOUBLING_FINITE THEN
  EXISTS_TAC `{NONE, SOME(&0,&0), SOME(&2,&0), SOME(--(&2),&0)}` THEN
  REWRITE_TAC[FLT4_CURVE_GROUP; FINITE_INSERT; FINITE_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MORDELL_WEIL_ISOG2; int_of_num_th; int_neg_th];
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[IN; FLT4_CURVE_CLAUSES; RATIONAL_NUM; RATIONAL_NEG_EQ;
      ec_curve];
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`ec_group(rational_field,&0,&0,&0,--(&4),&0)`; rand(rator(lhand w))]
     GROUP_POW_2)) THEN
    REWRITE_TAC[FLT4_CURVE_GROUP; IN; FLT4_CURVE_CLAUSES; ec_curve;
      RATIONAL_NUM; RATIONAL_NEG_EQ; ec_add; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_SIMP_TAC[IN; IN_INSERT; NOT_IN_EMPTY; FLT4_CURVE_HALVING]]);;

let FLT4_CURVE_EXPONENT_TWO = prove
 (`!p. ec_curve(rational_field,&0,&0,&0,--(&4),&0) p
       ==> ec_add(rational_field,&0,&0,&0,--(&4),&0) p p = NONE`,
  SUBGOAL_THEN
   `!p. p IN group_carrier(ec_group(rational_field,&0,&0,&0,--(&4),&0))
        ==> group_pow (ec_group(rational_field,&0,&0,&0,--(&4),&0)) p 2 =
            group_id(ec_group(rational_field,&0,&0,&0,--(&4),&0))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[GROUP_POW_2; FLT4_CURVE_GROUP; IN]] THEN
  MATCH_MP_TAC GROUP_EXPONENT_TWO_LEMMA THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO; FLT4_CURVE_FINITE;
      GROUP_POW_EQ_ID; DIVIDES_REFL];
    ASM_SMT_TAC[GROUP_POW_MUL; GROUP_POW; GROUP_POW_2; FLT4_CURVE_GROUP; IN;
      FLT4_CURVE_NO_FOUR_TORSION];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `n:num`)) THEN
  ABBREV_TAC `q = group_pow (ec_group(rational_field,&0,&0,&0,--(&4),&0))
                    p (m + 1)` THEN
  SUBGOAL_THEN `group_pow (ec_group(rational_field,&0,&0,&0,--(&4),&0)) p 2 =
                group_id(ec_group(rational_field,&0,&0,&0,--(&4),&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `p:(real#real)option` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real` SUBST_ALL_TAC))) THENL
     [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 FLT4_CURVE_GROUP)));
        GROUP_POW_ID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&0`; `--(&4)`; `&0`; `x:real`; `y:real`; `SUC(2 * m)`]
      NAGELL_LUTZ_INTEGRAL) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FLT4_CURVE_GROUP; IN]) THEN
    ASM_SIMP_TAC[NOT_SUC; INTEGER_CLOSED] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[EC_DISC_ISOG2_FORM] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      STRIP_TAC] THEN
    MP_TAC(SPEC_ALL FLT4_CURVE_INTEGRAL_DOUBLE) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_POW_2; FLT4_CURVE_GROUP; IN; GROUP_POW; GROUP_POW_MUL;
        GROUP_POW_ADD; GROUP_POW_1; GROUP_MUL_LID];
      DISCH_THEN SUBST_ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_2; FLT4_CURVE_GROUP; IN; EC_ADD_EQ_NONE;
      RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `group_pow (ec_group(rational_field,&0,&0,&0,--(&4),&0)) p
                (SUC(2 * m)) =
               group_id(ec_group(rational_field,&0,&0,&0,--(&4),&0))` THEN
  ASM_SIMP_TAC[group_pow; GROUP_POW_MUL; GROUP_POW_ID; GROUP_MUL_RID]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_flt4_iface;;
type_invention_error := ellport_flt4_tie;;

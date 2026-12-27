(* ========================================================================= *)
(* The Frobenius endomorphism of y^2 = x^3 + a x as a Gaussian integer.      *)
(*                                                                           *)
(* Let f be a finite field with q elements, of characteristic not 2, with an *)
(* element i such that i^2 = -1, let a be a nonzero element of f, and let    *)
(* iota be the automorphism (x,y) |-> (-x,i y) of E_a: y^2 = x^3 + a x. Then *)
(* there are integers u and v with q = u^2 + v^2 such that the q-power       *)
(* Frobenius of E_a is [u] + [v] o iota.                                     *)
(*                                                                           *)
(* At the generic point (EC_FENDO_GAUSSIAN, any field, any Weierstrass curve *)
(* with Delta <> 0): an endomorphism p that commutes with an endomorphism j  *)
(* such that j o j = -1 is [u] + [v] o j, with deg p = u^2 + v^2 and trace   *)
(* 2 u. The proof: with t the trace and d the degree of p, the endomorphism  *)
(* g = (2 p - t) o j has g o g = 4 d - t^2, which is a square c^2            *)
(* (EC_FENDO_CM_SQUARE in gauss.ml); since (g - c) o (g + c) = 0 and there   *)
(* are no zero divisors, g = c or g = -c (EC_FENDO_SQUARE_EQ); composing     *)
(* with j gives 2 p = t -+ c j; t and c are even since t^2 + c^2 = 4 d, and  *)
(* the endomorphisms have no torsion. For Frobenius and iota this is         *)
(* EC_FROB_GAUSSIAN.                                                         *)
(*                                                                           *)
(* On points (EC_QFROB_GAUSSIAN): for every algebraically closed field k     *)
(* and every monomorphism h: f -> k, the q-power Frobenius is [u] + [v] o    *)
(* iota on E_a(k), by base change of the identity at the generic point and   *)
(* specialization at all but finitely many points (EC_QFROB_AUT_GENERIC),    *)
(* and it is [-u] + [-v] o iota on the quadratic twist E_(l^2 a)(k) for      *)
(* every non-square l of f: for s in k with s^2 = l the map (x,y) |->        *)
(* (x/s^2,y/s^3) is an isomorphism from the twist to E_a that commutes with  *)
(* iota, and it anticommutes with Frobenius because s^q = -s                 *)
(* (FINITE_FIELD_NONSQUARE_SQRT_QPOW, EC_QFROB_AUT_TWIST).                   *)
(*                                                                           *)
(* On rational points (EC_GAUSSIAN_FROBENIUS): the points over f are fixed   *)
(* by Frobenius (EC_QFROB_AUT_FIXED), so [u]P + [v] iota(P) = P on E_a(f)    *)
(* and [-u]P + [-v] iota(P) = P on E_(l^2 a)(f); the trace of Frobenius is   *)
(* 2 u; and if a = -e^2 then u is odd and v is even, from the relation at    *)
(* the point (e,0) of order 2, whose image under iota is (-e,0).             *)
(*                                                                           *)
(* Sources: J. H. Silverman, The Arithmetic of Elliptic Curves (the          *)
(* endomorphism ring; curves over finite fields); K. Ireland and M. Rosen, A *)
(* Classical Introduction to Modern Number Theory (chapter 18, the curve     *)
(* y^2 = x^3 - D x); M. Bhargava and A. Burungale, A Diophantine definition  *)
(* of Z in Q (where 1 - pi and 1 + pi, pi the Frobenius, annihilate the      *)
(* points of the curve and of its twist over the residue field).             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/gauss.ml";;
needs "Elliptic/ecautend.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_gaussfrob_iface = !the_interface;;
let ellport_gaussfrob_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field, removed at the      *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The square root of -1 on y^2 = x^3 + a x, with its witness: the point     *)
(* [i](xi) = (-x,i y) is an endomorphism and its square is -1.               *)
(* ------------------------------------------------------------------------- *)

let EC_FAUTO_SQRT_MINUS1 = prove
 (`!f a i:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f)
        ==> (i,ring_0 f,ring_0 f,ring_0 f) IN
            ec_aut(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) /\
            ec_fendo(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
              (ec_fauto(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                 (i,ring_0 f,ring_0 f,ring_0 f)) /\
            ec_fcomp(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
              (ec_fauto(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                 (i,ring_0 f,ring_0 f,ring_0 f))
              (ec_fauto(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                 (i,ring_0 f,ring_0 f,ring_0 f)) =
            group_zpow
             (ec_group(ec_fcurve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)))
             (ec_generic(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
             (--(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SAU_DISC_A) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(i,ring_0 f,ring_0 f,ring_0 f) IN
    ec_aut(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_AUT_EQNS; RING_0; SAU_SQRT_MINUS1_NZ] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_FENDO_AUTO; RING_0] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_FCOMP_AUTO o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; ec_fendo; EC_FENDO_AUTO];
    DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (MP_TAC o ISPECL
    [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `a:A`;
     `ring_0 f:A`])
   [SAU_FPOLY_CONST_HOM; EC_FCURVE_GROUP; EC_GENERIC_ODD;
    EC_FFIELD_BASICS] THEN
  ASM_SIMP_TAC[RING_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MINUS1; IN] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `ec_curve E (ec_generic(f:A ring,a1,a2,a3,a4,a6))`)
        o concl)) THEN
  ASM_SIMP_TAC[ec_fauto; ec_fcurve; ec_generic; ec_neg; ec_curve] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (ec_ffield(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
     (ec_fpoly(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) (poly_const f i)) 2 =
    ring_neg (ec_ffield(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
     (ring_1 (ec_ffield(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 (f:A ring))))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SAU_COV_POINT_I; RING_NEG; RING_MUL; EC_FCOEFF_IN; RING_0;
    option_INJ; PAIR_EQ] THEN
  MATCH_MP_TAC(RING_RULE
   `!r i x y:B.
      i IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
      ring_pow r i 2 = ring_neg r (ring_1 r)
      ==> ring_neg r (ring_neg r x) = x /\
          ring_mul r i (ring_mul r i y) =
          ring_neg r (ring_add r y (ring_add r (ring_mul r (ring_0 r) x)
                                               (ring_0 r)))`) THEN
  ASM_SIMP_TAC[EC_FCOEFF_IN; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The element (2 p - t) o q of the square lemma, with its witness: for      *)
(* commuting endomorphisms p and q with q o q = -k, where t is the trace     *)
(* and d the degree of p, the endomorphism g = (2 p - t) o q has             *)
(* g o g = k (4 d - t^2).                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_FENDO_CM_GAMMA = prove
 (`!f a1 a2 a3 a4 a6:A p q k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q /\
        ec_fcomp(f,a1,a2,a3,a4,a6) p q = ec_fcomp(f,a1,a2,a3,a4,a6) q p /\
        ec_fcomp(f,a1,a2,a3,a4,a6) q q =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6)) (--k)
        ==> ec_fendo(f,a1,a2,a3,a4,a6)
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6))
                   (--(ec_ftrace(f,a1,a2,a3,a4,a6) p)))) /\
            ec_fendo(f,a1,a2,a3,a4,a6)
              (ec_fcomp(f,a1,a2,a3,a4,a6)
                (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     (ec_generic(f,a1,a2,a3,a4,a6))
                     (--(ec_ftrace(f,a1,a2,a3,a4,a6) p))))
                q) /\
            ec_fcomp(f,a1,a2,a3,a4,a6)
              (ec_fcomp(f,a1,a2,a3,a4,a6)
                (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     (ec_generic(f,a1,a2,a3,a4,a6))
                     (--(ec_ftrace(f,a1,a2,a3,a4,a6) p))))
                q)
              (ec_fcomp(f,a1,a2,a3,a4,a6)
                (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
                  (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     (ec_generic(f,a1,a2,a3,a4,a6))
                     (--(ec_ftrace(f,a1,a2,a3,a4,a6) p))))
                q) =
            group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_generic(f,a1,a2,a3,a4,a6))
              (k * (&4 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p) -
                    ec_ftrace(f,a1,a2,a3,a4,a6) p pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `b = group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6))
             (--(ec_ftrace(f,a1,a2,a3,a4,a6) p)))` THEN
  SUBGOAL_THEN
   `ec_fendo(f:A ring,a1,a2,a3,a4,a6) b /\
    ec_fcomp(f,a1,a2,a3,a4,a6) b q = ec_fcomp(f,a1,a2,a3,a4,a6) q b /\
    ec_fcomp(f,a1,a2,a3,a4,a6) b b =
    group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
      (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&0))
      (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
         (ec_generic(f,a1,a2,a3,a4,a6))
         (ec_ftrace(f,a1,a2,a3,a4,a6) p pow 2 -
          &4 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SEN_COMB_LEFT; SEN_COMB_RIGHT; SEN_COMB_FCOMP; EC_FENDO_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[EC_FENDO_FCOMP]; ALL_TAC] THEN
  ASM_SIMP_TAC[SEN_FCOMP_SQUARE_COMM; EC_FENDO_GROUP; SEN_COMB_LEFT] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ZPOW;
               GSYM GROUP_ZPOW_MUL; ECFDUAL_BASICS] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism whose square is c^2 is c or -c: (g - c) o (g + c) = 0     *)
(* by the characteristic equation of g, and there are no zero divisors.      *)
(* ------------------------------------------------------------------------- *)

let EC_FENDO_SQUARE_EQ = prove
 (`!f a1 a2 a3 a4 a6:A g c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) g /\
        ec_fcomp(f,a1,a2,a3,a4,a6) g g =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6)) (c pow 2)
        ==> g = group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (ec_generic(f,a1,a2,a3,a4,a6)) c \/
            g = group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (ec_generic(f,a1,a2,a3,a4,a6)) (--c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ECFDUAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FENDO_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(ecL#ecL)option`] ECFDUAL_ENDO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(ecL#ecL)option`] EC_FENDO_CHAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ch" o SYM) THEN
  SUBGOAL_THEN
   `group_zpow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) g
      (ec_ftrace(f,a1,a2,a3,a4,a6) g) =
    group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
      (ec_generic(f,a1,a2,a3,a4,a6))
      (c pow 2 + &(ec_fdeg(f,a1,a2,a3,a4,a6) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEN_GROUP_MUL_ZPOW_SHIFT THEN ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
       (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) g (&1))
       (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (ec_generic(f,a1,a2,a3,a4,a6)) (--c))`;
    `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
       (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) g (&1))
       (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (ec_generic(f,a1,a2,a3,a4,a6)) c)`]
   EC_FENDO_FCOMP_EQ_ID) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SEN_COMB_FCOMP; INT_ARITH `t * &1 * &1 + &1 * c + --c * &1:int =
    t`; INT_ARITH `--c * c - d * &1 * &1:int = --(c pow 2 + d)`;
    GSYM GROUP_ZPOW_ADD; INT_ADD_RINV; GROUP_ZPOW_0; GROUP_ZPOW_1] THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`; `g:(ecL#ecL)option`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `&0:int`; `c:int`]
     SEN_GROUP_MUL_ZPOW_SHIFT) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0; INT_ADD_LID];
    MP_TAC(ISPECL
     [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`; `g:(ecL#ecL)option`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `&0:int`; `--c:int`]
     SEN_GROUP_MUL_ZPOW_SHIFT) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0; INT_ADD_LID; INT_NEG_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism commuting with a square root of -1 is a Gaussian integer. *)
(* ------------------------------------------------------------------------- *)

(* Halving in an abelian group: if p^2 x^(-2u) = y^(2v) then                 *)
(* (p / (x^u y^v))^2 = 1.                                                    *)

let GFR_GROUP_HALVE = prove
 (`!G (p:A) x y u v.
        abelian_group G /\ p IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G /\
        group_mul G (group_zpow G p (&2)) (group_zpow G x (--(&2 * u))) =
        group_zpow G y (&2 * v)
        ==> group_zpow G
              (group_div G p
                 (group_mul G (group_zpow G x u) (group_zpow G y v)))
              (&2) = group_id G`,
  ASM_SMT_TAC[GROUP_ZPOW; GROUP_ZPOW_MUL; GROUP_ZPOW_NEG;
    ABELIAN_GROUP_DIV_ZPOW; GROUP_MUL; ABELIAN_GROUP_MUL_ZPOW;
    ECFDUAL_GROUP_CANCEL; GROUP_DIV_REFL]);;

(* The theorem: p = [u] + [v] q with deg p = u^2 + v^2 and trace 2 u. With   *)
(* b = 2 p - t and g = b o q: g o q = -b, and g = e with e^2 = 4 d - t^2,    *)
(* so b = -e q; then t = 2 u and e = 2 w, and v = -w.                        *)

let EC_FENDO_GAUSSIAN = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q /\
        ec_fcomp(f,a1,a2,a3,a4,a6) p q = ec_fcomp(f,a1,a2,a3,a4,a6) q p /\
        ec_fcomp(f,a1,a2,a3,a4,a6) q q =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6)) (--(&1))
        ==> ?u v:int.
              &(ec_fdeg(f,a1,a2,a3,a4,a6) p) = u pow 2 + v pow 2 /\
              ec_ftrace(f,a1,a2,a3,a4,a6) p = &2 * u /\
              p = group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                       (ec_generic(f,a1,a2,a3,a4,a6)) u)
                    (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                       q v)`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
  and gl = `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
  and xi = `ec_generic(f:A ring,a1,a2,a3,a4,a6)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL fl ECFDUAL_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL fl EC_FENDO_GROUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL fl EC_FCOMP_GENERIC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL (fl @ [t]) ECFDUAL_ENDO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))))
   [`p:(ecL#ecL)option`; `q:(ecL#ecL)option`] THEN
  MP_TAC(ISPECL (fl @ [`p:(ecL#ecL)option`; `q:(ecL#ecL)option`; `&1:int`])
    EC_FENDO_CM_GAMMA) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (fl @ [`p:(ecL#ecL)option`; `q:(ecL#ecL)option`; `1`])
    EC_FENDO_CM_SQUARE) THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN
  ABBREV_TAC `t = ec_ftrace(f:A ring,a1,a2,a3,a4,a6) p` THEN
  ABBREV_TAC `d = ec_fdeg(f:A ring,a1,a2,a3,a4,a6) p` THEN
  DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
  ABBREV_TAC
   `b = group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) (--t))` THEN
  ABBREV_TAC `g = ec_fcomp(f:A ring,a1,a2,a3,a4,a6) b q` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (fl @ [`b:(ecL#ecL)option`]) ECFDUAL_ENDO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`ec_fcomp(f:A ring,a1,a2,a3,a4,a6)`,
            [`g:(ecL#ecL)option`; `q:(ecL#ecL)option`]),
          list_mk_icomb "group_zpow"
            [gl; `b:(ecL#ecL)option`; `-- &1:int`]))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FCOMP_ASSOC; EC_FENDO_FCOMP_HOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [`g:(ecL#ecL)option`; `c:int`]) EC_FENDO_SQUARE_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     (mk_exists(`e:int`,mk_conj(`(e:int) pow 2 = c pow 2`,
        mk_eq(`g:(ecL#ecL)option`,
              list_mk_icomb "group_zpow" [gl; xi; `e:int`]))))
    (X_CHOOSE_THEN `e:int` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [DISJ_CASES_TAC th THENL
       [EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `--c:int` THEN ASM_REWRITE_TAC[INT_POW_NEG; ARITH]];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   (mk_eq(`b:(ecL#ecL)option`,
          list_mk_icomb "group_zpow" [gl; `q:(ecL#ecL)option`; `--e:int`]))
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_NEG; EC_FCOMP_LEFT; GROUP_ZPOW_MINUS1;
     GROUP_INV_INV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:int`; `e:int`] SPA_EVEN_SQUARES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[int_divides];
    REWRITE_TAC[int_divides]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int` SUBST_ALL_TAC)
   (X_CHOOSE_THEN `w:int` SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `--w:int`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [gl; `p:(ecL#ecL)option`; xi; `q:(ecL#ecL)option`;
                 `u:int`; `--w:int`] GFR_GROUP_HALVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_ARITH `&2 * --w:int = --(&2 * w)`]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_FENDO_ZPOW_EQ_ID o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[group_div] THEN
    REPEAT(FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; ARITH_EQ; GROUP_DIV_EQ_ID; GROUP_MUL;
    GROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius on y^2 = x^3 + a x at the generic point.                        *)
(* ------------------------------------------------------------------------- *)

let EC_FROB_GAUSSIAN = prove
 (`!(f:A ring) a i.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f)
        ==> ?u v:int.
              &(CARD(ring_carrier f)) = u pow 2 + v pow 2 /\
              ec_trace(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) = &2 * u /\
              ec_map (ec_ffrob(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                     (ec_generic(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)) =
              group_mul
               (ec_group(ec_fcurve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)))
               (group_zpow
                 (ec_group(ec_fcurve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)))
                 (ec_generic(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)) u)
               (group_zpow
                 (ec_group(ec_fcurve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)))
                 (ec_fauto(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                    (i,ring_0 f,ring_0 f,ring_0 f)) v)`,
  let fl = [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `a:A`;
            `ring_0 f:A`] in
  ASM_SMT_TAC[SAU_DISC_A; EC_FAUTO_SQRT_MINUS1; EC_FDEG_FROB; RING_0;
    EC_FENDO_GAUSSIAN; EC_FENDO_FROB; EC_FCOMP_FROB; ECFDUAL_ENDO]);;

(* ------------------------------------------------------------------------- *)
(* Base change of an identity "q-power of the generic point = [m] xi +       *)
(* [n] c(xi)" along a monomorphism of fields.                                *)
(* ------------------------------------------------------------------------- *)

(* The point c(xi) of an automorphism c under base change.                   *)

let EC_FBASE_FAUTO = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 u r s t.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f
        ==> ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k)
                   (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ec_fauto(k,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t)`,
  ASM_SMT_TAC[FRA_FBASE_BASICS; EC_FFIELD_BASICS;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; ec_fauto; ec_generic;
    SAU_EC_MAP_COV_POINT]);;

(* The identity over f gives the identity over k, with the images under h    *)
(* of the coefficients of the curve and of c.                                *)

let EC_FBASE_QPOW_AUT = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 u r s t q m n.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
               (ec_generic(f,a1,a2,a3,a4,a6)) =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) m)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) n)
        ==> ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) z q)
                   (ec_generic(k,h a1,h a2,h a3,h a4,h a6)) =
            group_mul (ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
              (group_zpow (ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
                 (ec_generic(k,h a1,h a2,h a3,h a4,h a6)) m)
              (group_zpow (ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
                 (ec_fauto(k,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t)) n)`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let fkl = [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
             `a4:A`; `a6:A`] in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_EC_COVS] o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL fkl EC_FBASE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "rhom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
   (fun th ->
      LABEL_TAC "gen" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[ec_generic; ec_map; option_INJ; PAIR_EQ]
        (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))))) THEN
  MP_TAC(ISPECL fkl EC_FBASE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ghom") THEN
  MP_TAC(ISPECL fl EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) z q)
           (ec_generic(k,(h:A->B) a1,h a2,h a3,h a4,h a6)) =
    ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k)
      (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z q)
              (ec_generic(f,a1,a2,a3,a4,a6)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[ec_generic; ec_map; RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[EC_FENDO_AUTO; ECFDUAL_ENDO; ECFDUAL_BASICS; GROUP_ZPOW;
    GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_ZPOW; EC_FBASE_FAUTO]);;


(* ------------------------------------------------------------------------- *)
(* From the generic point to the points over an algebraically closed field.  *)
(* ------------------------------------------------------------------------- *)

(* An identity "q-power of xi = [m] xi + [n] c(xi)" at the generic point     *)
(* specializes to "q-power of P = [m] P + [n] c(P)" at all but finitely many *)
(* affine points P.                                                          *)

let EC_QFROB_AUT_SPEC_FINITE = prove
 (`!k b1 b2 b3 b4 b6:A u r s t q m n.
        field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        (u,r,s,t) IN ec_aut(k,b1,b2,b3,b4,b6) /\
        ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
               (ec_generic(k,b1,b2,b3,b4,b6)) =
        group_mul (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_generic(k,b1,b2,b3,b4,b6)) m)
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_fauto(k,b1,b2,b3,b4,b6) (u,r,s,t)) n)
        ==> FINITE
             {(x,y) | ec_curve(k,b1,b2,b3,b4,b6) (SOME(x,y)) /\
                      ~(ec_qfrob k q (SOME(x,y)) =
                        ec_add (k,b1,b2,b3,b4,b6)
                          (group_zpow (ec_group(k,b1,b2,b3,b4,b6))
                             (SOME(x,y)) m)
                          (group_zpow (ec_group(k,b1,b2,b3,b4,b6))
                             (ec_cov_point k (u,r,s,t) (SOME(x,y))) n))}`,
  let kl = [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[ec_fauto] THEN DISCH_THEN(LABEL_TAC "rel") THEN
  MP_TAC(ISPECL (kl @ [`u:A`; `r:A`; `s:A`; `t:A`; `m:int`; `n:int`])
    EC_AUT_COMBINATION_SPEC_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "rel" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_CASES_TAC `ec_curve(k:A ring,b1,b2,b3,b4,b6) (SOME(x,y))` THEN
  ASM_SIMP_TAC[TMC_FSPEC_QPOW]);;


(* A relation fr(x) = [m] x + [n] c(x) between endomorphisms of an infinite  *)
(* abelian group that holds at all but finitely many elements holds          *)
(* everywhere.                                                               *)

let GFR_GROUP_REL = prove
 (`!G (fr:A->A) c m n.
        abelian_group G /\ INFINITE(group_carrier G) /\
        group_homomorphism(G,G) fr /\ group_homomorphism(G,G) c /\
        FINITE {x | x IN group_carrier G /\
                    ~(fr x =
                      group_mul G (group_zpow G x m) (group_zpow G (c x) n))}
        ==> !x. x IN group_carrier G
                ==> fr x =
                    group_mul G (group_zpow G x m) (group_zpow G (c x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC DLD_GROUP_COFINITE THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `c:A->A`; `m:int`; `n:int`]
    EC_AUT_GROUP_LINCOMB_HOM) THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL]);;

(* So over an algebraically closed field the identity at the generic point   *)
(* holds at every point, when the q-power map is an endomorphism of the      *)
(* group of points.                                                          *)

let EC_QFROB_AUT_RELATION = prove
 (`!k b1 b2 b3 b4 b6:A u r s t q m n.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        (u,r,s,t) IN ec_aut(k,b1,b2,b3,b4,b6) /\
        group_homomorphism(ec_group(k,b1,b2,b3,b4,b6),
                           ec_group(k,b1,b2,b3,b4,b6)) (ec_qfrob k q) /\
        ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
               (ec_generic(k,b1,b2,b3,b4,b6)) =
        group_mul (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_generic(k,b1,b2,b3,b4,b6)) m)
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_fauto(k,b1,b2,b3,b4,b6) (u,r,s,t)) n)
        ==> !p. ec_curve(k,b1,b2,b3,b4,b6) p
                ==> ec_qfrob k q p =
                    group_mul (ec_group(k,b1,b2,b3,b4,b6))
                      (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) p m)
                      (group_zpow (ec_group(k,b1,b2,b3,b4,b6))
                         (ec_cov_point k (u,r,s,t) p) n)`,
  let kl = [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   (kl @ [`u:A`; `r:A`; `s:A`; `t:A`; `q:num`; `m:int`; `n:int`])
   EC_QFROB_AUT_SPEC_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (kl @ [`u:A`; `r:A`; `s:A`; `t:A`]) EC_AUT_POINT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL kl VME_CURVE_INFINITE) THEN
  MP_TAC(ISPECL kl VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
                       ASSUME_TAC(last(CONJUNCTS th))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,b1,b2,b3,b4,b6)`; `ec_qfrob (k:A ring) q`;
                 `ec_cov_point (k:A ring) (u,r,s,t)`; `m:int`; `n:int`]
    GFR_GROUP_REL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && fst(dest_const(rator(concl th))) = "FINITE")) THEN
    MATCH_MP_TAC FRB_FINITE_OPTION THEN
    REWRITE_TAC[IN_ELIM_THM; IN] THEN MESON_TAC[];
    REWRITE_TAC[IN] THEN MESON_TAC[]]);;

(* An identity "Frobenius = [m] xi + [n] c(xi)" at the generic point of a    *)
(* curve over a finite field f holds at every point over an algebraically    *)
(* closed extension of f.                                                    *)

let EC_QFROB_AUT_GENERIC = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 u r s t m n.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) (ec_generic(f,a1,a2,a3,a4,a6)) =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6)) m)
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) n)
        ==> !p. ec_curve(k,h a1,h a2,h a3,h a4,h a6) p
                ==> ec_qfrob k (CARD(ring_carrier f)) p =
                    group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                      (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) p m)
                      (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                         (ec_cov_point k (h u,h r,h s,h t) p) n)`,
  let fkl = [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
             `a4:A`; `a6:A`] in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[ec_ffrob] THEN DISCH_THEN(LABEL_TAC "rel") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL fkl EC_QFROB_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC EC_QFROB_AUT_RELATION THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_EC_AUT; EC_COV_MONOMORPHIC_IMAGE; IN_EC_COVS];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    REWRITE_TAC[group_endomorphism];
    ASM_SIMP_TAC[EC_FBASE_QPOW_AUT]]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic twist over an extension field.                              *)
(* ------------------------------------------------------------------------- *)

(* A square root, in an extension k of the finite field f, of a non-square   *)
(* of f is negated by the q-power map, q = #f: it is not in f.               *)

let FINITE_FIELD_NONSQUARE_SQRT_QPOW = prove
 (`!f (k:B ring) (h:A->B) l s.
        field f /\ FINITE(ring_carrier f) /\ l IN ring_carrier f /\
        (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
        field k /\ ring_monomorphism(f,k) h /\
        s IN ring_carrier k /\ ring_pow k s 2 = h l
        ==> ~(s = ring_0 k) /\
            ring_pow k s (CARD(ring_carrier f)) = ring_neg k s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f /\ (h:A->B) c = s ==> F`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism; RING_POW; RING_HOMOMORPHISM_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_0; RING_HOMOMORPHISM_0; RING_POW_POW; RING_HOMOMORPHISM_POW;
    FINITE_FIELD_POW_CARD; INTEGRAL_DOMAIN_SQUARE_EQ; RING_POW;
    TME_FIXED_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* The change of variables (s,0,0,0) from y^2 = x^3 + s^4 b x to             *)
(* y^2 = x^3 + b x is an isomorphism of groups and commutes with every       *)
(* change of variables (j,0,0,0).                                            *)

let EC_COV_POINT_SCALE_X3_AX = prove
 (`!(f:A ring) b s j.
        field f /\ b IN ring_carrier f /\
        s IN ring_carrier f /\ ~(s = ring_0 f) /\
        j IN ring_carrier f /\ ~(j = ring_0 f)
        ==> group_isomorphism
              (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                        ring_mul f (ring_pow f s 4) b,ring_0 f),
               ec_group(f,ring_0 f,ring_0 f,ring_0 f,b,ring_0 f))
              (ec_cov_point f (s,ring_0 f,ring_0 f,ring_0 f)) /\
            (!p. ec_curve(f,ring_0 f,ring_0 f,ring_0 f,
                          ring_mul f (ring_pow f s 4) b,ring_0 f) p
                 ==> ec_cov_point f (s,ring_0 f,ring_0 f,ring_0 f)
                       (ec_cov_point f (j,ring_0 f,ring_0 f,ring_0 f) p) =
                     ec_cov_point f (j,ring_0 f,ring_0 f,ring_0 f)
                       (ec_cov_point f (s,ring_0 f,ring_0 f,ring_0 f) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_mul f (ring_pow f s 4) b:A`; `ring_0 f:A`;
      `s:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
     EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_SIMP_TAC[RING_0; RING_MUL; RING_POW; EC_COV_SCALE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    REPEAT CONJ_TAC THEN FIELD_TAC;
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_curve;
                option_INJ; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN FIELD_TAC]);;

(* If s^n = -s then the n-th power map anticommutes with the change of       *)
(* variables (s,0,0,0): ((x/s^2)^n,(y/s^3)^n) = (x^n/s^2,-(y^n/s^3)).        *)

let GFR_QFROB_COV_NEG = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 b s n p.
        field f /\ s IN ring_carrier f /\
        ring_pow f s n = ring_neg f s /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_qfrob f n (ec_cov_point f (s,ring_0 f,ring_0 f,ring_0 f) p) =
            ec_neg(f,ring_0 f,ring_0 f,ring_0 f,b,ring_0 f)
              (ec_cov_point f (s,ring_0 f,ring_0 f,ring_0 f)
                 (ec_qfrob f n p))`,
  REPLICATE_TAC 9 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_qfrob; ec_map;
    ec_cov_point; ec_neg; ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `ring_pow f (ring_pow f s 2) n = ring_pow f (s:A) 2 /\
    ring_pow f (ring_pow f s 3) n = ring_neg f (ring_pow f s 3)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_POW; RING_POW_NEG];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[CONJUNCT1(MATCH_MP RING_PULL_DIV th); RING_SUB_RZERO;
                 RING_MUL_LZERO; RING_ADD_RZERO; RING_POW; RING_0;
                 RING_DIV]) THEN
  ASM_SIMP_TAC[ring_div; RING_INV_NEG; RING_MUL_RNEG; RING_POW; RING_INV]);;

(* Transport of a relation between two endomorphisms along an isomorphism    *)
(* that commutes with the one and anticommutes with the other.               *)

let GFR_GROUP_TWIST = prove
 (`!G' G (psi:B->A) fr' fr j' j m n.
        abelian_group G' /\ abelian_group G /\
        group_isomorphism(G',G) psi /\
        (!x. x IN group_carrier G'
             ==> fr' x IN group_carrier G' /\ j' x IN group_carrier G') /\
        (!x. x IN group_carrier G'
             ==> fr(psi x) = group_inv G (psi(fr' x))) /\
        (!x. x IN group_carrier G' ==> j(psi x) = psi(j' x)) /\
        (!y. y IN group_carrier G
             ==> fr y = group_mul G (group_zpow G y m)
                                    (group_zpow G (j y) n))
        ==> !x. x IN group_carrier G'
                ==> fr' x = group_mul G' (group_zpow G' x (--m))
                                         (group_zpow G' (j' x) (--n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[group_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_HOMOMORPHISM_MUL;
    GROUP_HOMOMORPHISM_ZPOW; GROUP_INV_INV; ECFDUAL_ABELIAN_INV_MUL;
    GROUP_ZPOW_NEG; GROUP_HOMOMORPHISM_IN_CARRIER]);;

(* On the quadratic twist by a non-square l of f: if Frobenius is            *)
(* [m] + [n] iota on E_a(k) then it is [-m] + [-n] iota on E_(l^2 a)(k).     *)

let EC_QFROB_AUT_TWIST = prove
 (`!f (k:B ring) (h:A->B) a i l m n.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f) /\
        l IN ring_carrier f /\
        (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        (!p. ec_curve(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k) p
             ==> ec_qfrob k (CARD(ring_carrier f)) p =
                 group_mul
                   (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k))
                   (group_zpow
                     (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k))
                     p m)
                   (group_zpow
                     (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k))
                     (ec_cov_point k (h i,ring_0 k,ring_0 k,ring_0 k) p) n))
        ==> !p. ec_curve(k,ring_0 k,ring_0 k,ring_0 k,
                         h(ring_mul f (ring_pow f l 2) a),ring_0 k) p
                ==> ec_qfrob k (CARD(ring_carrier f)) p =
                    group_mul
                      (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                h(ring_mul f (ring_pow f l 2) a),ring_0 k))
                      (group_zpow
                        (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                  h(ring_mul f (ring_pow f l 2) a),ring_0 k))
                        p (--m))
                      (group_zpow
                        (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                  h(ring_mul f (ring_pow f l 2) a),ring_0 k))
                        (ec_cov_point k (h i,ring_0 k,ring_0 k,ring_0 k) p)
                        (--n))`,
  let k0 = [`k:B ring`; `ring_0 k:B`; `ring_0 k:B`; `ring_0 k:B`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `a':A = ring_mul f (ring_pow f l 2) a` THEN
  SUBGOAL_THEN `(a':A) IN ring_carrier f /\ ~(a' = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
     INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) l`; `2`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ; RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC_ALL FINITE_FIELD_NONSQUARE_SQRT_QPOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier k /\ h a' IN ring_carrier k /\
    h i IN ring_carrier k /\ h(ring_0 f) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_pow k s 4) ((h:A->B) a) = h a'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW;
     RING_POW_POW];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SAU_DISC_A) THEN
  MP_TAC(ISPECL [`f:A ring`; `a':A`] SAU_DISC_A) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `ring_0 f:A`; `ring_0 f:A`;
                 `ring_0 f:A`; `a:A`; `ring_0 f:A`] EC_QFROB_FINITE) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `ring_0 f:A`; `ring_0 f:A`;
                 `ring_0 f:A`; `a':A`; `ring_0 f:A`] EC_QFROB_FINITE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_pow k ((h:A->B) i) 2 = ring_neg k (ring_1 k) /\
    ~(ring_char(k:B ring) = 2) /\ ~(h a' = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_NEG; RING_1;
      RING_HOMOMORPHISM_1; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a'`; `(h:A->B) i`]
    EC_FAUTO_SQRT_MINUS1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) i`] SAU_SQRT_MINUS1_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (k0 @ [`(h:A->B) a'`; `ring_0 k:B`; `(h:A->B) i`;
                       `ring_0 k:B`; `ring_0 k:B`; `ring_0 k:B`])
    EC_AUT_POINT_HOM) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (k0 @ [`(h:A->B) a`; `ring_0 k:B`]) VME_EC_GROUP) THEN
  MP_TAC(ISPECL (k0 @ [`(h:A->B) a'`; `ring_0 k:B`]) VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    ASSUME_TAC(last(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a`; `s:B`; `(h:A->B) i`]
    EC_COV_POINT_SCALE_X3_AX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(k:B ring,ring_0 k,ring_0 k,ring_0 k,(h:A->B) a',ring_0 k)`;
    `ec_group(k:B ring,ring_0 k,ring_0 k,ring_0 k,(h:A->B) a,ring_0 k)`;
    `ec_cov_point (k:B ring) (s,ring_0 k,ring_0 k,ring_0 k)`;
    `ec_qfrob (k:B ring) (CARD(ring_carrier(f:A ring)))`;
    `ec_qfrob (k:B ring) (CARD(ring_carrier(f:A ring)))`;
    `ec_cov_point (k:B ring) ((h:A->B) i,ring_0 k,ring_0 k,ring_0 k)`;
    `ec_cov_point (k:B ring) ((h:A->B) i,ring_0 k,ring_0 k,ring_0 k)`;
    `m:int`; `n:int`] GFR_GROUP_TWIST) THEN
  ASM_REWRITE_TAC[IN] THEN
  ASM_SMT_TAC[GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM; group_endomorphism;
    GROUP_HOMOMORPHISM_IN_CARRIER; IN; GFR_QFROB_COV_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Descent to the rational points: they are fixed by Frobenius.              *)
(* ------------------------------------------------------------------------- *)

(* The image of a point over f is fixed by the q-power map, q = #f.          *)

let GFR_QFROB_MAP_FIXED = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 p.
        field f /\ FINITE(ring_carrier f) /\ ring_homomorphism(f,k) h /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_qfrob k (CARD(ring_carrier f)) (ec_map h p) = ec_map h p`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_qfrob; ec_map;
              ec_curve; option_INJ; PAIR_EQ] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; FINITE_FIELD_POW_CARD]);;

(* A change of variables commutes with a homomorphism of fields, on all      *)
(* points of a curve.                                                        *)

let GFR_MAP_COV_POINT = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 u r s t p.
        field k /\ ring_homomorphism(k,k') h /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) p
        ==> ec_map h (ec_cov_point k (u,r,s,t) p) =
            ec_cov_point k' (h u,h r,h s,h t) (ec_map h p)`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_map;
    ec_curve; SAU_EC_MAP_COV_POINT]);;

(* If Frobenius is [m] + [n] c on the points over an extension field k,      *)
(* then [m] P + [n] c(P) = P for every point P over f.                       *)

let EC_QFROB_AUT_FIXED = prove
 (`!f (k:B ring) (h:A->B) a1 a2 a3 a4 a6 u r s t m n.
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        (!p. ec_curve(k,h a1,h a2,h a3,h a4,h a6) p
             ==> ec_qfrob k (CARD(ring_carrier f)) p =
                 group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                   (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) p m)
                   (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                      (ec_cov_point k (h u,h r,h s,h t) p) n))
        ==> !p. ec_curve(f,a1,a2,a3,a4,a6) p
                ==> group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) p m)
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                         (ec_cov_point f (u,r,s,t) p) n) = p`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let fkl = [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
             `a4:A`; `a6:A`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_EC_COVS] o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL fkl EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL fl VME_EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SMT_TAC[EC_AUT_POINT_HOM; EC_MAP_INJECTIVE_ON_CURVE; GROUP_MUL;
    GROUP_ZPOW; IN; GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_ZPOW;
    GFR_MAP_COV_POINT; EC_CURVE_MAP; GFR_QFROB_MAP_FIXED;
    GROUP_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of an element of order dividing 2.                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_ZPOW_ORDER_2 = prove
 (`!G (x:A) n.
        x IN group_carrier G /\ group_mul G x x = group_id G
        ==> group_zpow G x n = if &2 divides n then group_id G else x`,
  REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[int_divides; GROUP_ZPOW_MUL; GROUP_ZPOW_ID; GROUP_ZPOW_2];
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` SUBST1_TAC o
      MATCH_MP SNT_INT_ODD) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_MUL; GROUP_ZPOW_ID;
                 GROUP_ZPOW_1; GROUP_MUL_LID; GROUP_ZPOW_2]]);;

(* ------------------------------------------------------------------------- *)
(* Parity: with full rational 2-torsion, u is odd and v is even.             *)
(* ------------------------------------------------------------------------- *)

(* If x and y are distinct elements of order 2 and [u] x + [v] y = x, then   *)
(* u is odd and v is even.                                                   *)

let GFR_ORDER_2_PARITY = prove
 (`!G (x:A) y u v.
        x IN group_carrier G /\ y IN group_carrier G /\
        group_mul G x x = group_id G /\ group_mul G y y = group_id G /\
        ~(x = group_id G) /\ ~(y = group_id G) /\ ~(y = x) /\
        group_mul G (group_zpow G x u) (group_zpow G y v) = x
        ==> ~(&2 divides u) /\ &2 divides v`,
  ASM_SMT_TAC[GROUP_ZPOW_ORDER_2; GROUP_MUL_LID; GROUP_ID;
    GROUP_RID_EQ]);;

(* On y^2 = x^3 - e^2 x the points (e,0) and iota(e,0) = (-e,0) are such a   *)
(* pair.                                                                     *)

let GFR_TWO_TORSION_PARITY = prove
 (`!(f:A ring) e i u v.
        field f /\ ~(ring_char f = 2) /\
        e IN ring_carrier f /\ ~(e = ring_0 f) /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f) /\
        group_mul
          (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                    ring_neg f (ring_pow f e 2),ring_0 f))
          (group_zpow
            (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                      ring_neg f (ring_pow f e 2),ring_0 f))
            (SOME(e,ring_0 f)) u)
          (group_zpow
            (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                      ring_neg f (ring_pow f e 2),ring_0 f))
            (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f)
               (SOME(e,ring_0 f))) v) =
        SOME(e,ring_0 f)
        ==> ~(&2 divides u) /\ &2 divides v`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_neg f e:A = e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_TWO_NZ; INTEGRAL_DOMAIN_RULE
     `integral_domain r /\ ~(ring_of_num r 2 = ring_0 r) /\
      (y:A) IN ring_carrier r /\ ring_neg r y = y ==> y = ring_0 r`];
    ALL_TAC] THEN
  ABBREV_TAC `a:A = ring_neg f (ring_pow f e 2)` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier f /\ ~(a = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_NEG; RING_POW; RING_NEG_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
      (SOME(e:A,ring_0 f)) /\
    ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
      (SOME(ring_neg f e,ring_0 f))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[ec_curve; RING_0; RING_NEG] THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SAU_COV_POINT_I; RING_0; RING_MUL_RZERO; VME_EC_GROUP;
    SAU_DISC_A] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)`;
    `SOME(e:A,ring_0 f:A)`; `SOME(ring_neg f e:A,ring_0 f:A)`;
    `u:int`; `v:int`] GFR_ORDER_2_PARITY) THEN
  ASM_SIMP_TAC[IN; option_DISTINCT; option_INJ; PAIR_EQ;
    SPA_EC_ADD_TWO_TORSION; RING_NEG; VME_EC_GROUP; RING_0; SAU_DISC_A]);;

(* ------------------------------------------------------------------------- *)
(* The main theorems.                                                        *)
(* ------------------------------------------------------------------------- *)

(* Frobenius on the points over an algebraically closed field: on E_a and    *)
(* on its quadratic twists, with the same u and v for all such fields.       *)

let EC_QFROB_GAUSSIAN = prove
 (`!(f:A ring) a i.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f)
        ==> ?u v:int.
              &(CARD(ring_carrier f)) = u pow 2 + v pow 2 /\
              ec_trace(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) = &2 * u /\
              (!(k:B ring) h p.
                  algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
                  ec_curve(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k) p
                  ==> ec_qfrob k (CARD(ring_carrier f)) p =
                      group_mul
                        (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k))
                        (group_zpow
                          (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k))
                          p u)
                        (group_zpow
                          (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,ring_0 k))
                          (ec_cov_point k (h i,ring_0 k,ring_0 k,ring_0 k) p)
                          v)) /\
              (!(k:B ring) h l p.
                  algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
                  l IN ring_carrier f /\
                  (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
                  ec_curve(k,ring_0 k,ring_0 k,ring_0 k,
                           h(ring_mul f (ring_pow f l 2) a),ring_0 k) p
                  ==> ec_qfrob k (CARD(ring_carrier f)) p =
                      group_mul
                        (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                  h(ring_mul f (ring_pow f l 2) a),ring_0 k))
                        (group_zpow
                          (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                    h(ring_mul f (ring_pow f l 2) a),ring_0 k))
                          p (--u))
                        (group_zpow
                          (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                    h(ring_mul f (ring_pow f l 2) a),ring_0 k))
                          (ec_cov_point k (h i,ring_0 k,ring_0 k,ring_0 k) p)
                          (--v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FROB_GAUSSIAN) THEN
  ASM_SMT_TAC[EC_FAUTO_SQRT_MINUS1; SAU_DISC_A;
    EC_QFROB_AUT_GENERIC; RING_0; RING_HOMOMORPHISM_0;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_QFROB_AUT_TWIST]);;

(* The consequences on the points over f itself: q = u^2 + v^2; 1 - (u + v   *)
(* iota) annihilates E_a(f); 1 + (u + v iota) annihilates the twist          *)
(* E_(l^2 a)(f) for every non-square l; u is odd and v is even when          *)
(* a = -e^2; the trace of Frobenius is 2 u.                                  *)

let EC_GAUSSIAN_FROBENIUS = prove
 (`!(f:A ring) a i.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f)
        ==> ?u v:int.
              &(CARD(ring_carrier f)) = u pow 2 + v pow 2 /\
              (!p. ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) p
                   ==> group_mul
                         (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                         (group_zpow
                           (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                           p u)
                         (group_zpow
                           (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                           (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) p)
                           v) = p) /\
              (!l p. l IN ring_carrier f /\
                     (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
                     ec_curve(f,ring_0 f,ring_0 f,ring_0 f,
                              ring_mul f (ring_pow f l 2) a,ring_0 f) p
                     ==> group_mul
                           (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                                     ring_mul f (ring_pow f l 2) a,ring_0 f))
                           (group_zpow
                             (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                                       ring_mul f (ring_pow f l 2) a,ring_0 f))
                             p (--u))
                           (group_zpow
                             (ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                                       ring_mul f (ring_pow f l 2) a,ring_0 f))
                             (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) p)
                             (--v)) = p) /\
              (!e. e IN ring_carrier f /\ a = ring_neg f (ring_pow f e 2)
                   ==> ~(&2 divides u) /\ &2 divides v) /\
              ec_trace(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) = &2 * u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(A#num)ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `i:A`]
   (INST_TYPE [`:A#num`,`:B`] EC_QFROB_GAUSSIAN)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (LABEL_TAC "ea" o SPECL [`k:(A#num)ring`; `h:A->A#num`])
     (LABEL_TAC "tw" o SPECL [`k:(A#num)ring`; `h:A->A#num`])))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASSUME_TAC(MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN (ASSUME `field(f:A ring)`))
    THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
       [`f:A ring`; `k:(A#num)ring`; `h:A->A#num`; `ring_0 f:A`; `ring_0 f:A`;
        `ring_0 f:A`; `a:A`; `ring_0 f:A`; `i:A`; `ring_0 f:A`; `ring_0 f:A`;
        `ring_0 f:A`; `u:int`; `v:int`] EC_QFROB_AUT_FIXED) THEN
      ASM_SMT_TAC[RING_0; SAU_DISC_A; EC_FAUTO_SQRT_MINUS1];
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `a':A = ring_mul f (ring_pow f l 2) a` THEN
    MP_TAC(ISPECL
     [`f:A ring`; `k:(A#num)ring`; `h:A->A#num`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_0 f:A`; `a':A`; `ring_0 f:A`; `i:A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_0 f:A`; `--u:int`; `--v:int`] EC_QFROB_AUT_FIXED) THEN
    ASM_SMT_TAC[RING_0; SAU_DISC_A; EC_FAUTO_SQRT_MINUS1; RING_MUL; RING_POW;
      INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0];
  DISCH_TAC THEN X_GEN_TAC `e:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(e:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_ZERO; RING_NEG_0];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL GFR_TWO_TORSION_PARITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ec_curve; RING_0] THEN RING_TAC]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_gaussfrob_iface;;
type_invention_error := ellport_gaussfrob_tie;;

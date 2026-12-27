(* ========================================================================= *)
(* The base-prism data of a prime p (a domain A with theta : A -> C_p,       *)
(* Teichmuller elements, brackets, Frobenius automorphisms) ON THE RING      *)
(* pbeal_ainf p f, FOR EVERY PRIME p (2 included), and the lemmas on them.   *)
(* The two Witt laws (BEAL_FONT_LIFT, BEAL_FONT_HOM_EXT) are in              *)
(* Beal/beal_lib_fontaine_witt.ml, the derivation D and the first-order      *)
(* comparison in Beal/beal_lib_fontaine_clear.ml.                            *)
(*                                                                           *)
(* THE DATA have no type and no predicate of their own: they are given by    *)
(* the pair (p,f) with beal_pabs p f (f the absolute value above p on the    *)
(* algebraic numbers, Beal/beal_cyclic_jets.ml), their components are the    *)
(* terms of the table below, and every law is a theorem BEAL_FONT_... with   *)
(* the hypothesis beal_pabs p f. Reasons: (1) the prism is a definite object *)
(* built on pbeal_ainf p f; (2) the Witt laws quantify over all rings and    *)
(* can only be polymorphic theorems about a definite ring; (3) the           *)
(* first-order comparison of the prism is derived from the algebraic lifts   *)
(* of THIS ring (Beal/pbeal_m5_alift.ml), which are not consequences of      *)
(* these laws.                                                               *)
(*                                                                           *)
(* THE TABLE (C_p = pbeal_cp f, the completion of the algebraic numbers for  *)
(* f, type cp; A = pbeal_ainf p f, elements int->cp).                        *)
(*   the domain A               pbeal_ainf p f         BEAL_FONT_DOMAIN      *)
(*   C_p, the norm of x, p in C_p                                            *)
(*                              pbeal_cp f, pbeal_cnorm f x,                 *)
(*                              ring_of_num (pbeal_cp f) p                   *)
(*   the valuation ring of C_p  beal_font_oc f         BEAL_FONT_OC          *)
(*   theta                      pbeal_theta 0          BEAL_FONT_THETA       *)
(*                              BEAL_FONT_NORM_LE, BEAL_FONT_UNIT (at s = 0) *)
(*   x is a Teichmuller element pbeal_rootsys p f x    BEAL_FONT_T           *)
(*   the bracket of x           beal_font_bracket p f x                      *)
(*                              BEAL_FONT_BRACKET_MEM, _BRACKET_SPEC         *)
(*   the Frobenius automorphisms and their inverses                          *)
(*                              beal_font_frob s, beal_font_frob_symm s      *)
(*                              BEAL_FONT_FROB_MEM, BEAL_FONT_FROB_TEICH     *)
(*  The lemmas:                                                              *)
(*   theta at the shift s       pbeal_theta s                                *)
(*                              BEAL_FONT_NORM_LE, BEAL_FONT_UNIT (for every *)
(*                              s), BEAL_FONT_AT_SHIFT_T_NE,                 *)
(*                              _AT_SHIFT_ADD_T                              *)
(*   the bracket moved by beal_font_frob_symm s                              *)
(*                              beal_font_br p f s x                         *)
(*                              BEAL_FONT_BR_MEM, _BR_SPEC, _BR_SUCC         *)
(*   p minus beal_font_br p f s p                                            *)
(*                              pbeal_xi p f s         BEAL_FONT_XI          *)
(*                              BEAL_FONT_DVD_OF_AT_SHIFT                    *)
(*   the norm of p in C_p       BEAL_FONT_NORM_P_POS                         *)
(*   pbeal_xi p f s at the other shifts; it is not zero                      *)
(*                              BEAL_FONT_NORM_SUCC_XI, _AT_SHIFT_XI_NE,     *)
(*                              _XI_NE                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - An element of A is a sequence c:int->cp, c n = theta(phi^-n a) (header  *)
(*   of Beal/pbeal_m4_defs.ml); the ring operations are coordinatewise       *)
(*   (PBEAL_M4_AINF_OPS). The Frobenius phi is the shift: beal_font_frob s x *)
(*   = \n. x (n - &s); theta o phi^s is the coordinate -s, pbeal_theta s.    *)
(* - The Teichmuller elements are the two-sided root systems (pbeal_rootsys: *)
(*   entries in the unit ball, b(n+1)^p = b n): a predicate, not a set       *)
(*   constant.                                                               *)
(* - beal_font_bracket p f x is a chosen root system with b(&0) = x for x in *)
(*   the unit ball of C_p, and the zero sequence otherwise (so that          *)
(*   BEAL_FONT_BRACKET_MEM holds for every x). For an integral algebraic     *)
(*   number t it is the chosen root system of Beal/pbeal_m4_defs.ml:         *)
(*   beal_font_bracket p f (pbeal_cemb f t) = pbeal_roots p f t              *)
(*   (BEAL_FONT_BRACKET_CEMB), and beal_font_br p f s (pbeal_cemb f t) =     *)
(*   pbeal_brk p f s t (BEAL_FONT_BR_CEMB); this tie is what makes the       *)
(*   first-order coefficient pbeal_del the D of the prism                    *)
(*   (Beal/beal_lib_fontaine_clear.ml).                                      *)
(* - That x is a unit is ring_unit A x; x divides y is ring_divides A x y;   *)
(*   p in A is ring_of_num A p; x ^ n is ring_pow; elements of C_p carry the *)
(*   hypothesis x IN ring_carrier (pbeal_cp f).                              *)
(* - The valuation ring of C_p is the ring beal_font_oc f on the closed unit *)
(*   ball (a subring_generated, so its operations are those of pbeal_cp f);  *)
(*   a ring homomorphism from it to a ring b is c:cp->B with                 *)
(*   ring_homomorphism (beal_font_oc f,b) c (BEAL_FONT_OC_HOM unfolds it).   *)
(* - BEAL_FONT_NORM_LE and BEAL_FONT_UNIT are stated for pbeal_theta s with  *)
(*   every s; theta itself is the case s = 0.                                *)
(* - Typing hypotheses are explicit: x IN ring_carrier (pbeal_ainf p f) for  *)
(*   the elements of A, x IN ring_carrier (pbeal_cp f) for those of C_p.     *)
(*                                                                           *)
(* Further theorems: BEAL_FONT_OC, _OC_HOM, _OC_HOM_INTO (the ring O_C);     *)
(* BEAL_FONT_BRACKET_CEMB, _BR_CEMB, _BR (the ties with                      *)
(* Beal/pbeal_m4_defs.ml and the coordinates of beal_font_br); the lemmas of *)
(* the proof of BEAL_FONT_UNIT: BEAL_FONT_GEOM (the geometric sum in a       *)
(* commutative ring), BEAL_FONT_PPOW_REAL, BEAL_FONT_UNIT_ONE_SUB (1 - p u   *)
(* is invertible in A_inf).                                                  *)
(* Proof of BEAL_FONT_UNIT: the digit a of x (PBEAL_M4_AINF_DIGIT_COORD) is  *)
(* a root system with entries of norm 1, hence invertible among the root     *)
(* systems, and x = a (1 - p u) with u in A_inf; the inverse of 1 - p u is   *)
(* the limit of the geometric series (PBEAL_M4_AINF_LIMIT).                  *)
(*                                                                           *)
(* Inputs (all proved for prime p /\ pbeal_pabs p f, which is beal_pabs p f  *)
(* by BEAL_PABS: no statement used here has a hypothesis on the parity of    *)
(* p): Beal/pbeal_m4_defs.ml (pbeal_cp, pbeal_rootsys, pbeal_ainf,           *)
(* pbeal_theta, pbeal_roots, pbeal_brk, pbeal_xi), Beal/pbeal_m4_cp.ml (the  *)
(* calculus of the norm), Beal/pbeal_m4_roots.ml (PBEAL_M4_RS_EXISTS,        *)
(* _RS_INDEX, _RS_OPS, _ROOTS_CONST, _ROOTS_NONZERO), Beal/pbeal_m4_ainf.ml  *)
(* (PBEAL_M4_AINF_OPS, _AINF_LIMIT, _AINF_DIGIT_COORD, _AINF_DOMAIN,         *)
(* _AINF_RS_ZERO), Beal/pbeal_m4_theta.ml (PBEAL_M4_THETA_HOM, _XI, _KERNEL, *)
(* _THETA_P_ALG), Beal/pbeal_m4_del.ml                                       *)
(* (PBEAL_M4_DEL_RS_EQ_0); Beal/beal_cyclic_jets.ml (beal_pabs).             *)
(* Arithmetic priority: real. Natural numbers (p, s, n, k) and integer       *)
(* indices are annotated in every binder.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m5_prelude.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/pbeal_m4_roots.ml";;
needs "Beal/pbeal_m4_ainf.ml";;
needs "Beal/pbeal_m4_theta.ml";;
needs "Beal/pbeal_m4_del.ml";;
needs "Beal/pbeal_m5_lift.ml";;
needs "Beal/beal_cyclic_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The valuation ring of C_p *)
let beal_font_oc = new_definition
 `beal_font_oc (f:complex->real) =
    subring_generated (pbeal_cp f)
      {x | x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1}`;;

(* The bracket: a chosen root system with entry x at 0 (the zero sequence    *)
(* for x outside the unit ball)                                              *)
let beal_font_bracket = new_definition
 `beal_font_bracket (p:num) (f:complex->real) (x:cp) =
    if x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
    then (@b. pbeal_rootsys p f b /\ b (&0) = x)
    else (\n:int. ring_0 (pbeal_cp f))`;;

(* The Frobenius s times, as a map: the shift by s *)
let beal_font_frob = new_definition
 `beal_font_frob (s:num) (x:int->cp) = (\n:int. x (n - &s))`;;

(* Its inverse *)
let beal_font_frob_symm = new_definition
 `beal_font_frob_symm (s:num) (x:int->cp) = (\n:int. x (n + &s))`;;

(* The bracket moved by beal_font_frob_symm s *)
let beal_font_br = new_definition
 `beal_font_br (p:num) (f:complex->real) (s:num) (x:cp) =
    beal_font_frob_symm s (beal_font_bracket p f x)`;;

(* ------------------------------------------------------------------------- *)
(* The valuation ring of C_p.                                                *)
(* ------------------------------------------------------------------------- *)

(* The ring O_C is the closed unit ball with the operations of C_p *)
let BEAL_FONT_OC = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f
        ==> ring_carrier (beal_font_oc f) =
              {x | x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1} /\
            ring_0 (beal_font_oc f) = ring_0 (pbeal_cp f) /\
            ring_1 (beal_font_oc f) = ring_1 (pbeal_cp f) /\
            ring_neg (beal_font_oc f) = ring_neg (pbeal_cp f) /\
            ring_add (beal_font_oc f) = ring_add (pbeal_cp f) /\
            ring_mul (beal_font_oc f) = ring_mul (pbeal_cp f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_font_oc; CONJUNCT2 SUBRING_GENERATED;
    CARRIER_SUBRING_GENERATED_SUBRING; PBEAL_M4_CP_NORM_CLAUSES; subring_of;
    SUBSET; IN_ELIM_THM; PBEAL_M4_CP_CARRIER; REAL_POS; REAL_LE_REFL;
    PBEAL_M4_CP_ADD_BOUND; PBEAL_M4_CP_MUL_LE]);;

(* A ring homomorphism out of O_C, unfolded *)
let BEAL_FONT_OC_HOM = prove
 (`!(p:num) (f:complex->real) (b:B ring) (c:cp->B).
        beal_pabs p f
        ==> (ring_homomorphism (beal_font_oc f,b) c <=>
             (!x. x IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f x <= &1
                  ==> c x IN ring_carrier b) /\
             c (ring_0 (pbeal_cp f)) = ring_0 b /\
             c (ring_1 (pbeal_cp f)) = ring_1 b /\
             (!x y. x IN ring_carrier (pbeal_cp f) /\
                    pbeal_cnorm f x <= &1 /\
                    y IN ring_carrier (pbeal_cp f) /\
                    pbeal_cnorm f y <= &1
                    ==> c (ring_add (pbeal_cp f) x y) =
                        ring_add b (c x) (c y)) /\
             (!x y. x IN ring_carrier (pbeal_cp f) /\
                    pbeal_cnorm f x <= &1 /\
                    y IN ring_carrier (pbeal_cp f) /\
                    pbeal_cnorm f y <= &1
                    ==> c (ring_mul (pbeal_cp f) x y) =
                        ring_mul b (c x) (c y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_FONT_OC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  GSYM CONJ_ASSOC] THEN
  ASM_SMT_TAC[RING_LNEG_UNIQUE; PBEAL_M4_CP_CARRIER; PBEAL_M4_CP_NORM_NEG;
    RING_ADD_RNEG]);;

(* A ring homomorphism into O_C *)
let BEAL_FONT_OC_HOM_INTO = prove
 (`!(p:num) (f:complex->real) (r:B ring) (h:B->cp).
        beal_pabs p f
        ==> (ring_homomorphism (r,beal_font_oc f) h <=>
             ring_homomorphism (r,pbeal_cp f) h /\
             (!x. x IN ring_carrier r ==> pbeal_cnorm f (h x) <= &1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_FONT_OC) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the base-prism data.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_FONT_DOMAIN = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f ==> integral_domain (pbeal_ainf p f)`,
  REWRITE_TAC[BEAL_PABS; PBEAL_M4_AINF_DOMAIN]);;

(* theta is a ring homomorphism, at every shift s *)
let BEAL_FONT_THETA = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> ring_homomorphism (pbeal_ainf p f,pbeal_cp f) (pbeal_theta s)`,
  REWRITE_TAC[BEAL_PABS; PBEAL_M4_THETA_HOM]);;

(* the values of theta have norm at most 1, at every shift s *)
let BEAL_FONT_NORM_LE = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_ainf p f)
        ==> pbeal_cnorm f (pbeal_theta s x) <= &1`,
  ASM_SMT_TAC[BEAL_PABS; pbeal_theta; PBEAL_M4_THETA_MEMBER_ENTRY]);;

(* The geometric sum in a commutative ring *)
let BEAL_FONT_GEOM = prove
 (`!(r:A ring) (w:A) (m:num).
        w IN ring_carrier r
        ==> ring_mul r (ring_sub r (ring_1 r) w)
                       (ring_sum r (0..m) (\i. ring_pow r w i)) =
            ring_sub r (ring_1 r) (ring_pow r w (m + 1))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; RING_POW; ADD_CLAUSES] THENL
   [REWRITE_TAC[ring_pow] THEN
    UNDISCH_TAC `(w:A) IN ring_carrier r` THEN
    SPEC_TAC(`w:A`,`w:A`) THEN RING_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    SUBGOAL_THEN
     `ring_sum r (0..m) (\i. ring_pow r (w:A) i) IN ring_carrier r /\
      ring_pow r w m IN ring_carrier r`
    MP_TAC THENL [ASM_SIMP_TAC[RING_SUM; RING_POW]; ALL_TAC] THEN
    UNDISCH_TAC `(w:A) IN ring_carrier r` THEN
    SPEC_TAC(`ring_sum r (0..m) (\i. ring_pow r (w:A) i)`,`s:A`) THEN
    SPEC_TAC(`ring_pow r (w:A) m`,`q:A`) THEN
    SPEC_TAC(`w:A`,`w:A`) THEN RING_TAC]);;

(* Real arithmetic of the powers of 1/p *)
let BEAL_FONT_PPOW_REAL = prove
 (`!(p:num) (k:num).
        prime p
        ==> inv (&p pow (k + 1)) <= inv (&p pow k) /\
            inv (&p) <= &1 /\ &0 <= inv (&p) /\ &0 < inv (&p pow k) /\
            inv (&p pow k) <= &1`,
  ASM_SMT_TAC[PBEAL_M4_CP_PRIME_REAL; REAL_LT_IMP_LE; REAL_LT_INV_EQ;
    REAL_LE_INV2; REAL_POW_MONO; REAL_POW_LE_1]);;

(* 1 - p u is invertible in A_inf (the geometric series) *)
let BEAL_FONT_UNIT_ONE_SUB = prove
 (`!(p:num) (f:complex->real) (u:int->cp).
        beal_pabs p f /\ u IN ring_carrier (pbeal_ainf p f)
        ==> ?l. l IN ring_carrier (pbeal_ainf p f) /\
                !n. ring_mul (pbeal_cp f)
                      (ring_sub (pbeal_cp f) (ring_1 (pbeal_cp f))
                         (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
                                   (u n)))
                      (l n) = ring_1 (pbeal_cp f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
                `\(i:num) (n:int). ring_pow (pbeal_cp f) ((u:int->cp) n) i`]
    PBEAL_M4_AINF_LIMIT) THEN
  ASM_SIMP_TAC[PBEAL_M4_AINF_RULES] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:int->cp` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:int` THEN
  SUBGOAL_THEN
   `(u:int->cp) n IN ring_carrier (pbeal_cp f) /\
    pbeal_cnorm f (u n) <= &1 /\
    (l:int->cp) n IN ring_carrier (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_THETA_MEMBER_ENTRY]; ALL_TAC] THEN
  ABBREV_TAC `w = ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
                           ((u:int->cp) n)` THEN
  SUBGOAL_THEN
   `w IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f w <= inv (&p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER; PBEAL_M4_CP_NORM_MUL;
                 PBEAL_M4_CP_NORM_P] THEN
    ASM_SMT_TAC[REAL_MUL_RID; REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_SMALL_EQ THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `f:complex->real`] THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER] THEN X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `n:int`]) THEN
  SUBGOAL_THEN
   `ring_sum (pbeal_cp f) (0..k)
      (\a. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP a))
                    (ring_pow (pbeal_cp f) ((u:int->cp) n) a)) =
    ring_sum (pbeal_cp f) (0..k) (\i. ring_pow (pbeal_cp f) w i)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_POW; RING_OF_NUM; RING_OF_NUM_EXP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pbeal_cp f`; `w:cp`; `k:num`] BEAL_FONT_GEOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ss = ring_sum (pbeal_cp f) (0..k) (\i. ring_pow (pbeal_cp f) w i)` THEN
  SUBGOAL_THEN `ss IN ring_carrier (pbeal_cp f)` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_FONT_PPOW_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f)
      (ring_mul (pbeal_cp f)
         (ring_sub (pbeal_cp f) (ring_1 (pbeal_cp f)) w) ((l:int->cp) n))
      (ring_1 (pbeal_cp f)) =
    ring_sub (pbeal_cp f)
      (ring_mul (pbeal_cp f)
         (ring_sub (pbeal_cp f) (ring_1 (pbeal_cp f)) w)
         (ring_sub (pbeal_cp f) (l n) ss))
      (ring_pow (pbeal_cp f) w (k + 1))`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_CP_SUB_BOUND THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `f:complex->real`;
                  `ring_sub (pbeal_cp f) ((l:int->cp) n) ss`;
                  `ring_sub (pbeal_cp f) (ring_1 (pbeal_cp f)) w`;
                  `inv (&p pow k)`] PBEAL_M4_CP_MUL_LE) THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_M4_CP_SUB_BOUND THEN ASM_SMT_TAC[PBEAL_M4_CP_CARRIER;
      PBEAL_M4_CP_NORM_1];
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `w:cp`; `k + 1`; `inv (&p)`]
      PBEAL_M4_CP_POW_BOUND) THEN
    ASM_REWRITE_TAC[GSYM REAL_INV_POW] THEN ASM_REAL_ARITH_TAC]);;

(* an element whose value under theta has norm 1 is a unit, at every shift s *)
let BEAL_FONT_UNIT = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_ainf p f) /\
        pbeal_cnorm f (pbeal_theta s x) = &1
        ==> ring_unit (pbeal_ainf p f) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_theta] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `x:int->cp`]
    PBEAL_M4_AINF_DIGIT_COORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int->cp` (X_CHOOSE_THEN `c:int->cp`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!n. (a:int->cp) n IN ring_carrier (pbeal_cp f) /\
         pbeal_cnorm f (a n) <= &1) /\
    (!n. (c:int->cp) n IN ring_carrier (pbeal_cp f) /\
         pbeal_cnorm f (c n) <= &1) /\
    (!n. (x:int->cp) n IN ring_carrier (pbeal_cp f))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[pbeal_rootsys; PBEAL_M4_THETA_MEMBER_ENTRY]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PBEAL_M4_CP_PRIME_REAL) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `pbeal_cnorm f ((a:int->cp) (-- &s)) = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(a:int->cp) (-- &s) =
      ring_sub (pbeal_cp f) ((x:int->cp) (-- &s))
        (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
                  ((c:int->cp) (-- &s)))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `-- &s:int` o check
        (fun th -> is_forall(concl th) &&
                   is_eq(snd(dest_forall(concl th))))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN PBEAL_M4_CP_RING_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `(x:int->cp) (-- &s)`;
                  `ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
                            ((c:int->cp) (-- &s))`]
      PBEAL_M4_CP_SUB_STRICT) THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER; PBEAL_M4_CP_NORM_MUL;
                 PBEAL_M4_CP_NORM_P] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    TRANS_TAC REAL_LET_TRANS `inv (&p) * &1` THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_cnorm f ((a:int->cp) (&0)) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_ROOTS_NORM_NEG; REAL_POW_EQ_1_IMP; EXP_EQ_0;
     PBEAL_M4_CP_NORM_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a:int->cp) (&0) = ring_0 (pbeal_cp f))` ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_NORM_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `a' = \n:int. ring_div (pbeal_cp f) (ring_1 (pbeal_cp f))
                          ((a:int->cp) n)` THEN
  SUBGOAL_THEN `pbeal_rootsys p f a'` ASSUME_TAC THENL
   [EXPAND_TAC "a'" THEN
    ASM_SIMP_TAC[PBEAL_M4_RS_OPS; PBEAL_M4_ROOTS_CONST; PBEAL_M4_CP_NORM_1;
      REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a' IN ring_carrier (pbeal_ainf p f) /\
    (!n. (a':int->cp) n IN ring_carrier (pbeal_cp f)) /\
    (!n. ring_mul (pbeal_cp f) ((a:int->cp) n) (a' n) = ring_1 (pbeal_cp f))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_THETA_MEMBER_RS; PBEAL_M4_THETA_DIV_MUL;
     PBEAL_M4_CP_FIELD; PBEAL_M4_CP_CARRIER; PBEAL_M4_ROOTS_NONZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
     `\n:int. ring_neg (pbeal_cp f)
               (ring_mul (pbeal_cp f) ((a':int->cp) n) ((c:int->cp) n))`]
    BEAL_FONT_UNIT_ONE_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN PBEAL_M4_AINF_TAC; ALL_TAC] THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int->cp` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ring_unit] THEN
  EXISTS_TAC `\n:int. ring_mul (pbeal_cp f) ((a':int->cp) n)
                               ((l:int->cp) n)` THEN
  CONJ_TAC THENL [PBEAL_M4_AINF_TAC; ALL_TAC] THEN
  REWRITE_TAC[PBEAL_M4_AINF_OPS] THEN
  GEN_REWRITE_TAC I [PBEAL_M4_AINF_FUN_EQ] THEN X_GEN_TAC `n:int` THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(l:int->cp) n IN ring_carrier (pbeal_cp f)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_THETA_MEMBER_ENTRY]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n:int` o check
    (fun th -> is_forall(concl th) &&
               is_eq(snd(dest_forall(concl th)))))) THEN
  REPEAT DISCH_TAC THEN PBEAL_M4_CP_RING_TAC);;

(* The Teichmuller elements are a submonoid of A that contains zero *)
let BEAL_FONT_T = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f
        ==> (!x. pbeal_rootsys p f x ==> x IN ring_carrier (pbeal_ainf p f)) /\
            pbeal_rootsys p f (ring_0 (pbeal_ainf p f)) /\
            pbeal_rootsys p f (ring_1 (pbeal_ainf p f)) /\
            (!x y. pbeal_rootsys p f x /\ pbeal_rootsys p f y
                   ==> pbeal_rootsys p f (ring_mul (pbeal_ainf p f) x y)) /\
            (!x (n:num). pbeal_rootsys p f x
                         ==> pbeal_rootsys p f (ring_pow (pbeal_ainf p f) x n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PBEAL_M4_AINF_OPS; PBEAL_M5_AINFP_POW; PBEAL_M4_ROOTS_CONST] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_THETA_MEMBER_RS];
    ASM_SMT_TAC[PBEAL_M4_RS_OPS];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
    ASM_SMT_TAC[PBEAL_M4_ROOTS_CONST; PBEAL_M4_RS_OPS]]);;

let BEAL_FONT_BRACKET_MEM = prove
 (`!(p:num) (f:complex->real) (x:cp).
        beal_pabs p f ==> pbeal_rootsys p f (beal_font_bracket p f x)`,
  ASM_SMT_TAC[BEAL_PABS; beal_font_bracket; PBEAL_M4_ROOTS_CONST;
    PBEAL_M4_RS_EXISTS]);;

let BEAL_FONT_BRACKET_SPEC = prove
 (`!(p:num) (f:complex->real) (x:cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f x <= &1
        ==> pbeal_theta 0 (beal_font_bracket p f x) = x`,
  ASM_SMT_TAC[BEAL_PABS; beal_font_bracket; pbeal_theta; PBEAL_M4_RS_EXISTS]);;

(* The bracket of an integral algebraic number is the chosen root system     *)
(* pbeal_roots p f t                                                         *)
let BEAL_FONT_BRACKET_CEMB = prove
 (`!(p:num) (f:complex->real) (t:complex).
        beal_pabs p f /\ t IN ring_carrier algebraic_numbers /\ f t <= &1
        ==> beal_font_bracket p f (pbeal_cemb f t) = pbeal_roots p f t`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_ROOTS_CEMB; beal_font_bracket; pbeal_roots]);;

(* The Frobenius and its inverse keep the Teichmuller elements *)
let BEAL_FONT_FROB_MEM = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ pbeal_rootsys p f x
        ==> pbeal_rootsys p f (beal_font_frob_symm s x) /\
            pbeal_rootsys p f (beal_font_frob s x)`,
  ASM_SIMP_TAC[BEAL_PABS; beal_font_frob; beal_font_frob_symm; INT_SUB;
    PBEAL_M4_THETA_RS_SHIFT]);;

let BEAL_FONT_FROB_TEICH = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ pbeal_rootsys p f x
        ==> beal_font_frob s x = ring_pow (pbeal_ainf p f) x (p EXP s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_font_frob; PBEAL_M5_AINFP_POW] THEN
  GEN_REWRITE_TAC I [PBEAL_M4_AINF_FUN_EQ] THEN ASM_SMT_TAC[PBEAL_M4_RS_INDEX;
    PBEAL_M4_THETA_RS_SHIFT; INT_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* The lemmas on the base-prism data.                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_FONT_AT_SHIFT_T_NE = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ pbeal_rootsys p f x /\
        ~(x = ring_0 (pbeal_ainf p f))
        ==> ~(pbeal_theta s x = ring_0 (pbeal_cp f))`,
  ASM_SMT_TAC[BEAL_PABS; pbeal_theta; PBEAL_M4_DEL_RS_EQ_0; PBEAL_M4_AINF_OPS;
    PBEAL_M4_AINF_RS_ZERO]);;

let BEAL_FONT_AT_SHIFT_ADD_T = prove
 (`!(p:num) (f:complex->real) (s:num) (n:num) (x:int->cp).
        beal_pabs p f /\ pbeal_rootsys p f x
        ==> pbeal_theta (s + n) x =
            ring_pow (pbeal_cp f) (pbeal_theta s x) (p EXP n)`,
  REWRITE_TAC[BEAL_PABS; pbeal_theta] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`;
                `\m:int. (x:int->cp) (m + -- &s)`; `n:num`]
    PBEAL_M4_RS_INDEX) THEN
  ASM_SMT_TAC[PBEAL_M4_THETA_RS_SHIFT; INT_OF_NUM_ADD; INT_ADD_LID]);;

(* The coordinates of beal_font_br *)
let BEAL_FONT_BR = prove
 (`!(p:num) (f:complex->real) (s:num) (x:cp) (n:int).
        beal_font_br p f s x n = beal_font_bracket p f x (n + &s)`,
  REWRITE_TAC[beal_font_br; beal_font_frob_symm]);;

(* beal_font_br of an integral algebraic number is pbeal_brk p f s t *)
let BEAL_FONT_BR_CEMB = prove
 (`!(p:num) (f:complex->real) (s:num) (t:complex).
        beal_pabs p f /\ t IN ring_carrier algebraic_numbers /\ f t <= &1
        ==> beal_font_br p f s (pbeal_cemb f t) = pbeal_brk p f s t`,
  SIMP_TAC[beal_font_br; BEAL_FONT_BRACKET_CEMB; beal_font_frob_symm;
           pbeal_brk]);;

let BEAL_FONT_BR_MEM = prove
 (`!(p:num) (f:complex->real) (s:num) (x:cp).
        beal_pabs p f ==> pbeal_rootsys p f (beal_font_br p f s x)`,
  SIMP_TAC[beal_font_br; BEAL_FONT_FROB_MEM; BEAL_FONT_BRACKET_MEM]);;

let BEAL_FONT_BR_SPEC = prove
 (`!(p:num) (f:complex->real) (s:num) (x:cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f x <= &1
        ==> pbeal_theta s (beal_font_br p f s x) = x`,
  ASM_SMT_TAC[BEAL_FONT_BRACKET_SPEC; pbeal_theta; BEAL_FONT_BR]);;

let BEAL_FONT_BR_SUCC = prove
 (`!(p:num) (f:complex->real) (s:num) (x:cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_cp f) /\
        pbeal_cnorm f x <= &1
        ==> pbeal_theta (s + 1) (beal_font_br p f s x) =
            ring_pow (pbeal_cp f) x p`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_FONT_BRACKET_SPEC; pbeal_theta; BEAL_FONT_BR;
    PBEAL_M4_RS_INDEX; BEAL_FONT_BRACKET_MEM; BEAL_PABS]);;

(* pbeal_xi p f s is p minus beal_font_br p f s p *)
let BEAL_FONT_XI = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> pbeal_xi p f s IN ring_carrier (pbeal_ainf p f) /\
            pbeal_xi p f s =
            ring_sub (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) p)
              (beal_font_br p f s (ring_of_num (pbeal_cp f) p))`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_XI; PBEAL_M4_THETA_P_ALG; BEAL_FONT_BR_CEMB;
    pbeal_xi]);;

let BEAL_FONT_DVD_OF_AT_SHIFT = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_ainf p f) /\
        pbeal_theta s x = ring_0 (pbeal_cp f)
        ==> ring_divides (pbeal_ainf p f) (pbeal_xi p f s) x`,
  ASM_SIMP_TAC[BEAL_PABS; ring_divides; PBEAL_M4_XI; PBEAL_M4_KERNEL]);;

(* The norm of p is positive, with its value *)
let BEAL_FONT_NORM_P_POS = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f
        ==> pbeal_cnorm f (ring_of_num (pbeal_cp f) p) = inv (&p) /\
            &0 < pbeal_cnorm f (ring_of_num (pbeal_cp f) p) /\
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p) < &1`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_CP_NORM_P; PBEAL_M4_CP_PRIME_REAL]);;

let BEAL_FONT_NORM_SUCC_XI = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> pbeal_cnorm f (pbeal_theta (s + 1) (pbeal_xi p f s)) =
            pbeal_cnorm f (ring_of_num (pbeal_cp f) p)`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_XI; PBEAL_M4_CP_NORM_P]);;

let BEAL_FONT_AT_SHIFT_XI_NE = prove
 (`!(p:num) (f:complex->real) (s:num) (t:num).
        beal_pabs p f /\ ~(t = s)
        ==> ~(pbeal_theta t (pbeal_xi p f s) = ring_0 (pbeal_cp f))`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_CP_NORM_0; PBEAL_M4_CP_PRIME_REAL; PBEAL_M4_XI;
    RPOW_POS_LT]);;

let BEAL_FONT_XI_NE = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f ==> ~(pbeal_xi p f s = ring_0 (pbeal_ainf p f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:num`; `s + 1`]
    BEAL_FONT_AT_SHIFT_XI_NE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(s + 1 = s)`; pbeal_theta;
                  PBEAL_M4_AINF_OPS]);;

type_invention_error := false;;

(* ========================================================================= *)
(* THE TWO WITT LAWS OF THE BASE-PRISM DATA (BEAL_FONT_LIFT and              *)
(* BEAL_FONT_HOM_EXT; the other laws are in Beal/beal_lib_fontaine.ml) FOR   *)
(* THE RING pbeal_ainf p f, for every prime p (2 included): A_inf modulo p^n *)
(* against the truncated Witt vectors.                                       *)
(*                                                                           *)
(*   BEAL_FONT_HOM_EXT    two homomorphisms from A_inf to a ring b in which  *)
(*                        a power of p is zero are equal if they are equal   *)
(*                        on the Teichmuller elements                        *)
(*   BEAL_FONT_LIFT       for a ring b in which p is zero and a homomorphism *)
(*                        c from O_C to b there is a homomorphism h from     *)
(*                        A_inf to the Witt vectors of length n over b that  *)
(*                        sends a Teichmuller element x to the Teichmuller   *)
(*                        vector of c z, z a root of order p EXP m of        *)
(*                        theta x (from BEAL_FONT_LIFT_ROOT)                 *)
(*  In these statements:                                                     *)
(*   beal_witt p n b      the Witt vectors of length n over b                *)
(*                        (Beal/beal_lib_witt.ml), for EVERY length n        *)
(*   beal_witt_teich b n a                                                   *)
(*                        the Teichmuller vector of a                        *)
(*   c:cp->B with ring_homomorphism (beal_font_oc f,b) c                     *)
(*                        a homomorphism from O_C to b                       *)
(*   ring_of_num b p = ring_0 b                                              *)
(*                        p is zero in b                                     *)
(*   ring_of_num b (p EXP N) = ring_0 b, N universally quantified            *)
(*                        p is nilpotent in b                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The lift maps into beal_witt p n b for every n; the ring of all Witt    *)
(*   vectors does not occur.                                                 *)
(* - BEAL_FONT_LIFT_ROOT names the element z of BEAL_FONT_LIFT: for a        *)
(*   Teichmuller element x (a root system) it is the entry x (&m), whose     *)
(*   p^m-th power is theta x = x (&0).                                       *)
(* - BEAL_FONT_HOM_EXT: the two homomorphisms are equal on the carrier of    *)
(*   pbeal_ainf p f (HOL functions are total).                               *)
(*                                                                           *)
(* Proofs. BEAL_FONT_HOM_EXT: by PBEAL_M4_AINF_DIGIT an element is a root    *)
(* system plus p times an element, so the difference of two homomorphisms    *)
(* that agree on the root systems is divisible by every power of p           *)
(* (BEAL_FONT_HOM_EXT_LEMMA).                                                *)
(* BEAL_FONT_LIFT (neither A_inf / p, nor the late ghost map beal_witt_late  *)
(* of Beal/beal_lib_witt.ml, nor the inverse of a bijection occur). Write    *)
(* A = pbeal_ainf p f and n = k + 1 (for n = 0 the target is the zero ring). *)
(* The ghost component k is a ring homomorphism w : W_n(A) -> A              *)
(* (BEAL_WITT_GHOST), w (v) = sum_(i<=k) p^i v_i^(p^(k-i)).                  *)
(* (1) BEAL_FONT_WITT_GHOST_SURJ: w is onto modulo p^n. By digits x = a +    *)
(*     p x' with a root system a; a root system is the p^j-th power of its   *)
(*     shift by j (BEAL_FONT_WITT_ROOT); induction with the recursion        *)
(*     w_(k+1) (v) = v_0^(p^(k+1)) + p w_k (v_1, v_2, ...)                   *)
(*     (BEAL_FONT_WITT_GHOST_SUC, in any ring).                              *)
(* (2) BEAL_FONT_WITT_GHOST_INJ: if p^n divides w (v) then p divides every   *)
(*     slot of v. This rests on BEAL_FONT_WITT_PERFECT (p divides y^(p^j)    *)
(*     only if p divides y: the digit of y is a root system all of whose     *)
(*     entries have norm at most 1/p, hence zero, PBEAL_M4_AINF_RS_SMALL)    *)
(*     and on p not being a zero divisor of A (BEAL_FONT_WITT_P_REGULAR).    *)
(* (3) Let g : A -> A / p^n be the quotient map (BEAL_FONT_WITT_QUOT) and    *)
(*     psi x = c (x (&m - &k)), a ring homomorphism A -> B that kills p A    *)
(*     (BEAL_FONT_WITT_EVAL). By (1) g o w is an epimorphism of W_n(A) onto  *)
(*     A / p^n; by (2) its kernel lies in the kernel of W_n(psi) =           *)
(*     beal_witt_map psi : W_n(A) -> W_n(B). So W_n(psi) factors through it  *)
(*     (RING_HOMOMORPHISM_EPIMORPHISM_FACTOR): hb o (g o w) = W_n(psi), and  *)
(*     the lift is hb o g. For a root system x the Teichmuller vector of     *)
(*     its shift y by k has w = y^(p^k) = x (BEAL_WITT_GHOST_TEICH), so the  *)
(*     lift of x is W_n(psi) of that vector, the Teichmuller vector of       *)
(*     psi y = c (x (&m)) (BEAL_WITT_MAP_TEICH).                             *)
(* So A / p^n is the image of W_n(A) under the ghost component with the      *)
(* kernel of the vectors with all slots divisible by p, that is              *)
(* A / p^n = W_n(A / p): the comparison of A_inf with the Witt vectors in    *)
(* the header of Beal/pbeal_m4_defs.ml, in the form needed here.             *)
(*                                                                           *)
(* The lemmas of the proofs: BEAL_FONT_WITT_QUOT, _GHOST_SUC,                *)
(* _GHOST_0, _PPOW_LE, _PERFECT, _P_REGULAR, _RING1, _RING2, _GHOST_INJ,     *)
(* _ROOT, _GHOST_SURJ, _EVAL; BEAL_FONT_HOM_EXT_LEMMA; BEAL_FONT_LIFT_ROOT.  *)
(*                                                                           *)
(* Inputs: Beal/beal_lib_fontaine.ml; Beal/beal_lib_witt.ml (the Witt        *)
(* vectors for every prime: BEAL_WITT, _CARRIER, _GHOST, _GHOST_IN_CARRIER,  *)
(* _GHOST_TEICH, _MAP, _MAP_TEICH, _TEICH; it loads                          *)
(* Tensor/rh_marginal_witt_packing.ml); of Beal/pbeal_m4_ainf.ml,            *)
(* Beal/pbeal_m4_roots.ml and Beal/pbeal_m4_cp.ml PBEAL_M4_AINF_DIGIT,       *)
(* _AINF_DIGIT_COORD, _AINF_RS_SMALL, _AINF_DOMAIN, _RS_INDEX,               *)
(* PBEAL_M4_CP_POW_CONG_ITER (all for prime p /\ pbeal_pabs p f, no          *)
(* condition on the parity of p).                                            *)
(* Arithmetic priority: real. Natural numbers and integers are annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m5_prelude.ml";;
needs "Beal/pbeal_m5_lift.ml";;
needs "Beal/beal_lib_witt.ml";;
needs "Beal/beal_lib_fontaine.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A ring has a quotient by the multiples of an element *)
let BEAL_FONT_WITT_QUOT = prove
 (`!(r:A ring) (d:A).
        d IN ring_carrier r
        ==> ?(t:(A->bool) ring) (g:A->A->bool).
                ring_epimorphism (r,t) g /\
                !x. x IN ring_carrier r
                    ==> (g x = ring_0 t <=> ring_divides r d x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `quotient_ring r (ideal_generated r {d:A})` THEN
  EXISTS_TAC `ring_coset r (ideal_generated r {d:A})` THEN
  SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {d:A}`]
    RING_KERNEL_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ring_kernel; EXTENSION;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]);;

(* The ghost component k + 1 from the first slot and the ghost *)
(* component k of the other slots, in any ring *)
let BEAL_FONT_WITT_GHOST_SUC = prove
 (`!(p:num) (r:C ring) (k:num) (x:num->C).
        (!i. x i IN ring_carrier r)
        ==> beal_witt_ghost p r (SUC k) x =
            ring_add r (ring_pow r (x 0) (p EXP (SUC k)))
              (ring_mul r (ring_of_num r p)
                 (beal_witt_ghost p r k (\i. x (SUC i))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_witt_ghost; NUMSEG_LE] THEN
  MP_TAC(ISPECL
   [`r:C ring`;
    `\i. ring_mul r (ring_of_num r (p EXP i))
                    (ring_pow r ((x:num->C) i) (p EXP (SUC k - i)))`;
    `0`; `SUC k`] RING_SUM_CLAUSES_LEFT) THEN
  ASM_SIMP_TAC[LE_0; RING_MUL; RING_OF_NUM; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EXP; SUB_0; RING_OF_NUM_1; RING_MUL_LID; RING_POW] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ADD1; RING_SUM_OFFSET] THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) - (i + 1) = k - i`; GSYM ADD1; EXP;
              RING_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_NUM; RING_POW] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_OF_NUM; RING_MUL; RING_POW]);;

(* The ghost component 0 *)
let BEAL_FONT_WITT_GHOST_0 = prove
 (`!(p:num) (r:C ring) (x:num->C).
        x 0 IN ring_carrier r ==> beal_witt_ghost p r 0 x = x 0`,
  SIMP_TAC[beal_witt_ghost; ARITH_RULE `i <= 0 <=> i = 0`; SING_GSPEC;
           RING_SUM_SING; SUB_REFL; EXP; RING_OF_NUM_1; RING_MUL_LID;
           RING_POW_1]);;

(* Real arithmetic *)
let BEAL_FONT_WITT_PPOW_LE = prove
 (`!(p:num) (j:num). prime p ==> inv (&p pow (j + 1)) <= inv (&p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` PBEAL_M4_CP_PRIME_REAL) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ARITH_TAC);;

(* A_inf / p is perfect: p divides y^(p^j) only if p divides y *)
let BEAL_FONT_WITT_PERFECT = prove
 (`!(p:num) (f:complex->real) (j:num) (y:int->cp).
        beal_pabs p f /\ y IN ring_carrier (pbeal_ainf p f) /\
        ring_divides (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) p)
                     (ring_pow (pbeal_ainf p f) y (p EXP j))
        ==> ring_divides (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) p) y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_divides; RING_OF_NUM; PBEAL_M5_AINFP_POW;
              PBEAL_M4_AINF_OPS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `y:int->cp`]
    PBEAL_M4_AINF_DIGIT_COORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int->cp` (X_CHOOSE_THEN `c:int->cp`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!n. (a:int->cp) n IN ring_carrier (pbeal_cp f) /\
         pbeal_cnorm f (a n) <= &1) /\
    (!n. (c:int->cp) n IN ring_carrier (pbeal_cp f) /\
         pbeal_cnorm f (c n) <= &1) /\
    (!n. (x:int->cp) n IN ring_carrier (pbeal_cp f) /\
         pbeal_cnorm f (x n) <= &1) /\
    (!n. (y:int->cp) n IN ring_carrier (pbeal_cp f) /\
         pbeal_cnorm f (y n) <= &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[pbeal_rootsys; PBEAL_M4_THETA_MEMBER_ENTRY]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `j:num`] BEAL_FONT_PPOW_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:int->cp) = (\n. ring_0 (pbeal_cp f))` ASSUME_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_AINF_RS_SMALL THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`;
                  `\m:int. (a:int->cp) (m + (&n + &j))`; `j:num`]
      PBEAL_M4_RS_INDEX) THEN
    ASM_SIMP_TAC[PBEAL_M4_THETA_RS_SHIFT] THEN
    REWRITE_TAC[INT_ARITH `-- &j + (&n + &j):int = &n`; INT_ADD_LID] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ABBREV_TAC `n' = (&n + &j):int` THEN
    SUBGOAL_THEN
     `ring_pow (pbeal_cp f) ((a:int->cp) n') (p EXP j) =
      ring_add (pbeal_cp f)
        (ring_sub (pbeal_cp f) (ring_pow (pbeal_cp f) (a n') (p EXP j))
                               (ring_pow (pbeal_cp f) ((y:int->cp) n') (p EXP j)))
        (ring_pow (pbeal_cp f) (y n') (p EXP j))`
    SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_M4_CP_ADD_BOUND THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv (&p pow (0 + j + 1))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC PBEAL_M4_CP_POW_CONG_ITER THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n':int` o check
          (fun th -> is_forall(concl th) &&
                     is_eq(snd(dest_forall(concl th))))) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `ring_sub (pbeal_cp f) ((a:int->cp) n')
            (ring_add (pbeal_cp f) (a n')
               (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
                         ((c:int->cp) n'))) =
          ring_neg (pbeal_cp f)
            (ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) p) (c n'))`
        SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[PBEAL_M4_CP_NORM_NEG; PBEAL_M4_CP_NORM_MUL;
          PBEAL_M4_CP_NORM_P; PBEAL_M4_CP_CARRIER; ADD_CLAUSES; REAL_POW_1] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[ADD_CLAUSES; BEAL_FONT_WITT_PPOW_LE]];
      FIRST_X_ASSUM(MP_TAC o C AP_THM `n':int`) THEN
      BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[PBEAL_M4_CP_NORM_MUL; PBEAL_M4_CP_NORM_P;
                   PBEAL_M4_CP_CARRIER] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c:int->cp` THEN ASM_SMT_TAC[RING_ADD_LZERO; PBEAL_M4_CP_CARRIER]);;

(* p is not a zero divisor of A_inf *)
let BEAL_FONT_WITT_P_REGULAR = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f
        ==> ring_regular (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) p)`,
  ASM_SMT_TAC[BEAL_PABS; INTEGRAL_DOMAIN_REGULAR; PBEAL_M4_AINF_DOMAIN;
    RING_OF_NUM; PBEAL_M4_AINF_OPS; PBEAL_M4_CP_NUM_EQ_0]);;

(* A ring identity *)
let BEAL_FONT_WITT_RING1 = prove
 (`!(r:A ring) a b. a IN ring_carrier r /\ b IN ring_carrier r
                   ==> ring_sub r (ring_add r a b) b = a /\
                       ring_sub r (ring_add r a b) a = b`,
  RING_TAC);;

(* If p^(k+1) divides the ghost component k of a vector over A_inf *)
(* then p divides its slots up to k (the map of the header is injective) *)
let BEAL_FONT_WITT_GHOST_INJ = prove
 (`!(p:num) (f:complex->real) (k:num) (v:num->int->cp).
     beal_pabs p f /\ (!i. v i IN ring_carrier (pbeal_ainf p f)) /\
     ring_divides (pbeal_ainf p f)
       (ring_of_num (pbeal_ainf p f) (p EXP (k + 1)))
       (beal_witt_ghost p (pbeal_ainf p f) k v)
     ==> !i. i <= k
             ==> ring_divides (pbeal_ainf p f)
                   (ring_of_num (pbeal_ainf p f) p) (v i)`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `beal_pabs p f` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_FONT_WITT_P_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] BEAL_FONT_WITT_PERFECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "perfect") THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ABBREV_TAC `r = pbeal_ainf p f` THEN POP_ASSUM(K ALL_TAC) THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [ALL_TAC; X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `v:num->int->cp` THEN STRIP_TAC THENL
   [ASM_SMT_TAC[BEAL_FONT_WITT_GHOST_0];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_divides r (ring_of_num r (p EXP (SUC k + 1)))
                   (beal_witt_ghost p r (SUC k) (v:num->int->cp))` THEN
  ASM_SIMP_TAC[BEAL_FONT_WITT_GHOST_SUC] THEN
  ABBREV_TAC `G = beal_witt_ghost p r k (\i. (v:num->int->cp) (SUC i))` THEN
  SUBGOAL_THEN `(G:int->cp) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[BEAL_WITT_GHOST_IN_CARRIER]; ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC `P = ring_of_num (r:(int->cp)ring) p` THEN
  SUBGOAL_THEN `(P:int->cp) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `z = ring_pow r ((v:num->int->cp) 0) (p EXP SUC k)` THEN
  SUBGOAL_THEN `(z:int->cp) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (r:(int->cp)ring) (p EXP (SUC k + 1)) =
    ring_mul r (P:int->cp) (ring_of_num r (p EXP (k + 1))) /\
    ring_of_num r (p EXP (SUC k + 1)) = ring_pow r P (SUC k + 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r (P:int->cp) (G:int->cp) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (P:int->cp) (z:int->cp)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:(int->cp)ring`; `z:int->cp`;
                   `ring_mul r (P:int->cp) (G:int->cp)`]
      BEAL_FONT_WITT_RING1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(CONJUNCT1 th)]) THEN
    MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_of_num (r:(int->cp)ring) (p EXP (SUC k + 1))` THEN
      ASM_SMT_TAC[RING_DIVIDES_POW_LE; RING_POW_1];
      ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (P:int->cp) ((v:num->int->cp) 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (ring_of_num r (p EXP (SUC k + 1))) (z:int->cp)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_pow r (P:int->cp) (p EXP SUC k)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      MATCH_MP_TAC RING_DIVIDES_POW_LE THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `SUC k` LT_POW2_REFL) THEN
      MP_TAC(SPECL [`2`; `p:num`; `SUC k`] EXP_MONO_LE_IMP) THEN
      ASM_SIMP_TAC[PRIME_GE_2] THEN ARITH_TAC;
      ASM_SMT_TAC[RING_DIVIDES_POW_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (ring_of_num r (p EXP (k + 1))) (G:int->cp)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DIVIDES_LMUL2_REGULAR; RING_OF_NUM; BEAL_FONT_WITT_RING1;
     RING_DIVIDES_SUB];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `\i. (v:num->int->cp) (SUC i)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[LE_SUC]);;

(* The difference of two homomorphisms that agree on the root *)
(* systems is divisible by every power of p *)
let BEAL_FONT_HOM_EXT_LEMMA = prove
 (`!(p:num) (f:complex->real) (b:B ring) (h:(int->cp)->B) (g:(int->cp)->B).
        beal_pabs p f /\
        ring_homomorphism (pbeal_ainf p f,b) h /\
        ring_homomorphism (pbeal_ainf p f,b) g /\
        (!x. pbeal_rootsys p f x ==> h x = g x)
        ==> !(n:num) (x:int->cp).
                x IN ring_carrier (pbeal_ainf p f)
                ==> ?y. y IN ring_carrier (pbeal_ainf p f) /\
                        ring_sub b (h x) (g x) =
                        ring_mul b (ring_of_num b (p EXP n))
                                   (ring_sub b (h y) (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (pbeal_ainf p f)
         ==> (h:(int->cp)->B) x IN ring_carrier b) /\
    (!x. x IN ring_carrier (pbeal_ainf p f)
         ==> (g:(int->cp)->B) x IN ring_carrier b)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[RING_OF_NUM_1; RING_MUL_LID; RING_SUB];
    ALL_TAC] THEN
  X_GEN_TAC `x:int->cp` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int->cp`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int->cp` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `y:int->cp`]
    PBEAL_M4_AINF_DIGIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int->cp` (X_CHOOSE_THEN `z:int->cp`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `z:int->cp` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(k:(int->cp)->B).
      ring_homomorphism (pbeal_ainf p f,b) k
      ==> k (ring_add (pbeal_ainf p f) a
               (ring_mul (pbeal_ainf p f)
                  (ring_of_num (pbeal_ainf p f) p) z)) =
          ring_add b (k a) (ring_mul b (ring_of_num b p) (k z))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_RING_OF_NUM; RING_MUL; RING_OF_NUM;
       PBEAL_M4_THETA_MEMBER_RS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP; RING_OF_NUM_MUL] THEN
  SUBGOAL_THEN
   `(g:(int->cp)->B) a IN ring_carrier b /\
    (h:(int->cp)->B) z IN ring_carrier b /\ g z IN ring_carrier b /\
    ring_of_num b (p EXP n) IN ring_carrier b /\
    ring_of_num b p IN ring_carrier b`
  MP_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM; PBEAL_M4_THETA_MEMBER_RS]; ALL_TAC] THEN
  SPEC_TAC(`(g:(int->cp)->B) a`,`u:B`) THEN
  SPEC_TAC(`(h:(int->cp)->B) z`,`v:B`) THEN
  SPEC_TAC(`(g:(int->cp)->B) z`,`w:B`) THEN
  SPEC_TAC(`ring_of_num (b:B ring) (p EXP n)`,`q:B`) THEN
  SPEC_TAC(`ring_of_num (b:B ring) p`,`pp:B`) THEN
  RING_TAC THEN
  ASM_SIMP_TAC[]);;

let BEAL_FONT_HOM_EXT = prove
 (`!(p:num) (f:complex->real) (b:B ring) (h:(int->cp)->B) (g:(int->cp)->B)
    (N:num).
        beal_pabs p f /\
        ring_of_num b (p EXP N) = ring_0 b /\
        ring_homomorphism (pbeal_ainf p f,b) h /\
        ring_homomorphism (pbeal_ainf p f,b) g /\
        (!x. pbeal_rootsys p f x ==> h x = g x)
        ==> !x. x IN ring_carrier (pbeal_ainf p f) ==> h x = g x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_FONT_HOM_EXT_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`N:num`; `x:int->cp`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int->cp` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(h:(int->cp)->B) x IN ring_carrier b /\ g x IN ring_carrier b /\
    h y IN ring_carrier b /\ g y IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUB_EQ_0; RING_MUL_LZERO; RING_SUB]);;

(* A root system is the p^k-th power of its shift by k *)
let BEAL_FONT_WITT_ROOT = prove
 (`!(p:num) (f:complex->real) (k:num) (a:int->cp).
        beal_pabs p f /\ pbeal_rootsys p f a
        ==> pbeal_rootsys p f (beal_font_frob_symm k a) /\
            beal_font_frob_symm k a IN ring_carrier (pbeal_ainf p f) /\
            ring_pow (pbeal_ainf p f) (beal_font_frob_symm k a) (p EXP k) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_FONT_FROB_MEM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_FONT_T) THEN
  ASM_SIMP_TAC[BEAL_FONT_FROB_MEM; GSYM BEAL_FONT_FROB_TEICH; beal_font_frob;
    beal_font_frob_symm; INT_ARITH `(n - &k) + &k:int = n`; ETA_AX]);;

let BEAL_FONT_WITT_RING2 = prove
 (`!(r:A ring) a u w q.
        a IN ring_carrier r /\ u IN ring_carrier r /\ w IN ring_carrier r /\
        q IN ring_carrier r
        ==> ring_sub r (ring_add r a (ring_mul r q u))
                       (ring_add r a (ring_mul r q w)) =
            ring_mul r q (ring_sub r u w)`,
  RING_TAC);;

(* Every element of A_inf is, modulo p^(k+1), the ghost component *)
(* k of a vector of length k + 1 (the map of the header is surjective) *)
let BEAL_FONT_WITT_GHOST_SURJ = prove
 (`!(p:num) (f:complex->real) (k:num) (x:int->cp).
    beal_pabs p f /\ x IN ring_carrier (pbeal_ainf p f)
    ==> ?v. (!i. v i IN ring_carrier (pbeal_ainf p f)) /\
            (!i. k < i ==> v i = ring_0 (pbeal_ainf p f)) /\
            ring_divides (pbeal_ainf p f)
              (ring_of_num (pbeal_ainf p f) (p EXP (k + 1)))
              (ring_sub (pbeal_ainf p f) x
                 (beal_witt_ghost p (pbeal_ainf p f) k v))`,
  GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `beal_pabs p f` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_AINF_DIGIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "digit") THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`] BEAL_FONT_WITT_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "root") THEN
  SUBGOAL_THEN
   `!a. pbeal_rootsys p f a ==> a IN ring_carrier (pbeal_ainf p f)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PBEAL_M4_THETA_MEMBER_RS]; ALL_TAC] THEN
  ABBREV_TAC `r = pbeal_ainf p f` THEN POP_ASSUM(K ALL_TAC) THEN
  ABBREV_TAC `P = ring_of_num (r:(int->cp)ring) p` THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [ALL_TAC; X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `x:int->cp` THEN DISCH_TAC THEN
  USE_THEN "digit" (MP_TAC o SPEC `x:int->cp`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int->cp` (X_CHOOSE_THEN `y:int->cp`
    STRIP_ASSUME_TAC)) THENL
   [EXISTS_TAC `\i:num. if i = 0 then (a:int->cp) else ring_0 r` THEN
    ASM_SMT_TAC[RING_0; BEAL_FONT_WITT_GHOST_0; BEAL_FONT_WITT_RING1;
      RING_DIVIDES_RMUL; RING_DIVIDES_REFL; RING_MUL; RING_OF_NUM];
    REMOVE_THEN "ih" (MP_TAC o SPEC `y:int->cp`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->int->cp` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "root" (MP_TAC o SPECL [`SUC k`; `a:int->cp`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC `a1 = beal_font_frob_symm (SUC k) (a:int->cp)` THEN
    STRIP_TAC THEN
    ABBREV_TAC `G = beal_witt_ghost p r k (w:num->int->cp)` THEN
    EXISTS_TAC `\i:num. if i = 0 then (a1:int->cp) else w (i - 1)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `SUC k < i ==> ~(i = 0)`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `r:(int->cp)ring`; `k:num`;
                   `\i:num. if i = 0 then (a1:int->cp) else w (i - 1)`]
      BEAL_FONT_WITT_GHOST_SUC) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1; ETA_AX] THEN ASM_SMT_TAC[BEAL_FONT_WITT_RING2;
      RING_OF_NUM_MUL; EXP; RING_DIVIDES_LMUL2; BEAL_WITT_GHOST_IN_CARRIER;
        RING_OF_NUM]]);;

(* The evaluation at an integer index followed by c is a ring *)
(* homomorphism that kills the multiples of p *)
let BEAL_FONT_WITT_EVAL = prove
 (`!(p:num) (f:complex->real) (b:B ring) (c:cp->B) (j:int).
        beal_pabs p f /\ ring_of_num b p = ring_0 b /\
        ring_homomorphism (beal_font_oc f,b) c
        ==> ring_homomorphism (pbeal_ainf p f,b) (\x. c (x j)) /\
            !x. ring_divides (pbeal_ainf p f)
                  (ring_of_num (pbeal_ainf p f) p) x
                ==> c (x j) = ring_0 b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (pbeal_ainf p f,beal_font_oc f) (\x:int->cp. x j)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_FONT_OC_HOM_INTO; ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
      PBEAL_M4_AINF_OPS; PBEAL_M4_THETA_MEMBER_ENTRY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (pbeal_ainf p f,b) (\x:int->cp. (c:cp->B) (x j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; o_DEF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int->cp` THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `w:int->cp` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN
   `(c:cp->B) (ring_mul (pbeal_ainf p f)
                 (ring_of_num (pbeal_ainf p f) p) w j) =
    (\x:int->cp. c (x j))
      (ring_mul (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) p) w)`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ASSUME
   `ring_homomorphism (pbeal_ainf p f,b) (\x:int->cp. (c:cp->B) (x j))`) THEN
  SPEC_TAC(`\x:int->cp. (c:cp->B) (x j)`,`h:(int->cp)->B`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

(* The lift with the root named: a Teichmuller element x goes to *)
(* the Teichmuller vector of c (x (&m)) *)
let BEAL_FONT_LIFT_ROOT = prove
 (`!(p:num) (f:complex->real) (b:B ring) (c:cp->B) (m:num) (n:num).
        beal_pabs p f /\
        ring_of_num b p = ring_0 b /\
        ring_homomorphism (beal_font_oc f,b) c
        ==> ?h. ring_homomorphism (pbeal_ainf p f,beal_witt p n b) h /\
                !x. pbeal_rootsys p f x
                    ==> h x = beal_witt_teich b n (c (x (&m)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `\x:int->cp. ring_0 (beal_witt p 0 (b:B ring))` THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; RING_0; RING_NEG_0;
      RING_ADD_LZERO; RING_MUL_LZERO] THEN
    ASM_SIMP_TAC[BEAL_WITT; beal_witt_teich];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`pbeal_ainf p f`;
                 `ring_of_num (pbeal_ainf p f) (p EXP (k + 1))`]
    BEAL_FONT_WITT_QUOT) THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((int->cp)->bool)ring`
    (X_CHOOSE_THEN `g1:(int->cp)->(int->cp)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `b:B ring`; `c:cp->B`;
                 `&m - &k:int`] BEAL_FONT_WITT_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (beal_witt p (k + 1) (pbeal_ainf p f),t:((int->cp)->bool)ring)
      ((g1:(int->cp)->(int->cp)->bool) o
       beal_witt_ghost p (pbeal_ainf p f) k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `pbeal_ainf p f` THEN ASM_SMT_TAC[BEAL_WITT_GHOST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism
      (beal_witt p (k + 1) (pbeal_ainf p f),t:((int->cp)->bool)ring)
      ((g1:(int->cp)->(int->cp)->bool) o
       beal_witt_ghost p (pbeal_ainf p f) k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism];
        ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
       (BINDER_CONV o LAND_CONV o RAND_CONV)
       [SYM(CONJUNCT2(GEN_REWRITE_RULE I [ring_epimorphism] th))]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:int->cp` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MP_TAC(SPEC_ALL BEAL_FONT_WITT_GHOST_SURJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->int->cp` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:num->int->cp` THEN
    ASM_SIMP_TAC[BEAL_WITT_CARRIER; o_THM;
                 ARITH_RULE `k + 1 <= j ==> k < j`] THEN
    ASM_SMT_TAC[BEAL_WITT_GHOST_IN_CARRIER; RING_SUB; RING_HOMOMORPHISM_SUB;
      RING_SUB_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_witt p (k + 1) (pbeal_ainf p f)`;
    `t:((int->cp)->bool)ring`;
    `beal_witt p (k + 1) (b:B ring)`;
    `(g1:(int->cp)->(int->cp)->bool) o beal_witt_ghost p (pbeal_ainf p f) k`;
    `beal_witt_map (\x:int->cp. (c:cp->B) (x (&m - &k))):
       (num->int->cp)->(num->B)`]
   RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_WITT_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM; o_THM] THEN
      ASM_SMT_TAC[BEAL_WITT_CARRIER; BEAL_WITT; beal_witt_map; FUN_EQ_THM;
        RING_HOMOMORPHISM_0; BEAL_FONT_WITT_GHOST_INJ;
        BEAL_WITT_GHOST_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hb:((int->cp)->bool)->num->B`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(hb:((int->cp)->bool)->num->B) o
              (g1:(int->cp)->(int->cp)->bool)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `x:int->cp` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `k:num`; `x:int->cp`]
    BEAL_FONT_WITT_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = beal_font_frob_symm k (x:int->cp)` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `beal_witt_teich (pbeal_ainf p f) (k + 1) (y:int->cp)`) THEN
  ASM_SIMP_TAC[BEAL_WITT_TEICH; o_THM; BEAL_WITT_GHOST_TEICH] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_WITT_MAP_TEICH] THEN
  ASM_SMT_TAC[beal_font_frob_symm]);;

(* The lift, to the length n *)
let BEAL_FONT_LIFT = prove
 (`!(p:num) (f:complex->real) (b:B ring) (c:cp->B) (m:num) (n:num).
        beal_pabs p f /\
        ring_of_num b p = ring_0 b /\
        ring_homomorphism (beal_font_oc f,b) c
        ==> ?h. ring_homomorphism (pbeal_ainf p f,beal_witt p n b) h /\
                !x. pbeal_rootsys p f x
                    ==> ?z. z IN ring_carrier (pbeal_cp f) /\
                            pbeal_cnorm f z <= &1 /\
                            h x = beal_witt_teich b n (c z) /\
                            pbeal_theta 0 x =
                            ring_pow (pbeal_cp f) z (p EXP m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_FONT_LIFT_ROOT) THEN
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M4_RS_INDEX; pbeal_theta;
    pbeal_rootsys]);;

type_invention_error := false;;

(* ========================================================================= *)
(* A_inf[1/p], integer slots, congruences modulo xi_s^b: the tools of the    *)
(* files Beal/pbeal_m5_*.ml beyond the files Beal/pbeal_m4_*.ml. (The        *)
(* algebraic lifts are in Beal/pbeal_m5_alift.ml.)                           *)
(*                                                                           *)
(* Source: HEIGHT Section 2.2 (Algebraic lifts: the unique Q-algebra lift of *)
(* the algebraic numbers to the thickenings A_inf[1/p]/(xi^b)) and Section   *)
(* 9.1 (readings in the thickening after inverting p); the papers are named  *)
(* in the head of Beal/pbeal_m4_defs.ml.                                     *)
(*                                                                           *)
(* The model is that of Beal/pbeal_m4_defs.ml: an element of A_inf is the    *)
(* sequence of its evaluations theta(phi^-n a), n an integer; A_inf[1/p] is  *)
(* the ring pbeal_ainfp p f of the sequences c with p^N c in A_inf.          *)
(*                                                                           *)
(* Notation: p prime, pbeal_pabs p f; s, s' integer slots; theta_s =         *)
(* pbeal_zth s (the coordinate -s); xi_s = pbeal_zxi p f s; "c = c' modulo   *)
(* xi_s^b" is pbeal_xcong p f s b c c' (the difference is xi_s^b q with q in *)
(* A_inf[1/p]).                                                              *)
(*                                                                           *)
(* Statements.                                                               *)
(* - PBEAL_M5_AINFP_OPS, PBEAL_M5_AINFP_POW: the operations of A_inf[1/p]    *)
(*   are coordinatewise, hence those of A_inf.                               *)
(* - PBEAL_M5_AINFP, _AINFP_SUBSET, _AINFP_DOMAIN, _AINFP_SHIFT: the         *)
(*   carrier; A_inf is contained in it; integral domain; shifts of the       *)
(*   index.                                                                  *)
(* - PBEAL_M5_ZTH_NUM, _ZBRK_NUM, _ZXI_NUM: at a slot &k the objects are     *)
(*   pbeal_theta k, pbeal_brk p f k, pbeal_xi p f k of                       *)
(*   Beal/pbeal_m4_defs.ml.                                                  *)
(* - PBEAL_M5_ZTH_HOM, _ZTH_SURJ, _ZTH_SURJP, _ZTH_KERNEL, _ZTH_KERNELP:     *)
(*   theta_s is a ring homomorphism, onto the unit ball from A_inf and onto  *)
(*   C_p from A_inf[1/p], with kernel xi_s A_inf, xi_s A_inf[1/p].           *)
(* - PBEAL_M5_ZBRK: the bracket at the slot s of an integral t.              *)
(* - PBEAL_M5_ZXI: xi_s is a nonzero element of A_inf in the kernel of       *)
(*   theta_s.                                                                *)
(* - PBEAL_M5_XCONG_REFL, _SYM, _TRANS, _ADD, _MUL, _ZTH, _INV, _CANCEL: the *)
(*   congruence calculus: an equivalence compatible with the operations;     *)
(*   theta_s of congruent elements; an element with nonzero evaluation is    *)
(*   invertible modulo xi_s^b; cancellation of a power of xi_s.              *)
(*                                                                           *)
(* Lemmas of general use. All with prime p and pbeal_pabs p f unless marked  *)
(* [no hyp].                                                                 *)
(* - PBEAL_M5_LIFT_AINFP_ENTRY [no hyp]: the entries of an element of        *)
(*   A_inf[1/p] are in C_p. PBEAL_M5_LIFT_AINFP_SCALE: the carrier as an     *)
(*   implication (entries in C_p and p^N c in A_inf for some N).             *)
(*   PBEAL_M5_LIFT_AINF_AINFP: members of A_inf are members of A_inf[1/p].   *)
(*   PBEAL_M5_LIFT_AINF_EQ [no hyp]: a sequence equal in every coordinate to *)
(*   a member of A_inf is a member.                                          *)
(* - PBEAL_M5_LIFT_PPOW: p^N is a nonzero element of C_p, with its inverse.  *)
(*   PBEAL_M5_LIFT_SCALE_BALL: for x in C_p some p^N x is in the unit ball.  *)
(*   PBEAL_M5_LIFT_DIVP: q in A_inf gives q / p^N in A_inf[1/p].             *)
(* - PBEAL_M5_LIFT_ZXI_MEM, _ZXI_IN: xi_s is in A_inf, xi_s and its powers   *)
(*   are in A_inf[1/p].                                                      *)
(*   PBEAL_M5_LIFT_ZXI_ENTRY [no hyp]: the entry n of xi_s is                *)
(*   p - pbeal_roots p f (Cx(&p)) (n + s). PBEAL_M5_LIFT_ZXI_THETA [no hyp]: *)
(*   theta_(s+m)(xi_s) = pbeal_theta m (pbeal_xi p f 0) and                  *)
(*   theta_s'(xi_(s'+m)) = pbeal_theta 0 (pbeal_xi p f m).                   *)
(* - PBEAL_M5_LIFT_XCONG_NEG: congruence of negatives.                       *)
(*   PBEAL_M5_LIFT_XCONG_1: congruence modulo xi_s is equality of the        *)
(*   evaluations theta_s. PBEAL_M5_LIFT_XCONG_LAYER: xi_s^j z and xi_s^j z'  *)
(*   are congruent modulo xi_s^(j+1) exactly when theta_s z = theta_s z'.    *)
(* - PBEAL_M5_LIFT_GEOM (any ring): 1 - u divides 1 - u^b.                   *)
(*   PBEAL_M5_LIFT_EQS_TAC: moves the equations between sequences from the   *)
(*   assumptions into the goal (before PBEAL_M4_DEL_RING_TAC).               *)
(*                                                                           *)
(* Inputs: PBEAL_M4_CP_FIELD, _CP_NUM_EQ_0, _CP_NORM_0, _CP_NORM_MUL,        *)
(* _CP_NORM_PPOW, _CP_PRIME_REAL (Beal/pbeal_m4_cp.ml); PBEAL_M4_RS_EXISTS,  *)
(* PBEAL_M4_ROOTS (Beal/pbeal_m4_roots.ml); PBEAL_M4_AINF_OPS,               *)
(* _AINF_CARRIER, _AINF_DOMAIN and the tactic PBEAL_M4_AINF_TAC              *)
(* (Beal/pbeal_m4_ainf.ml); PBEAL_M4_AINF_CP, _AINF_PROD, _AINF_FUN_EQ       *)
(* (Beal/pbeal_m4_ainf_a.ml); PBEAL_M4_THETA_MEMBER_RS, _THETA_MEMBER_SHIFT, *)
(* _THETA_RS_SHIFT, _THETA_PI, _THETA_XI_ENTRY,                              *)
(* PBEAL_M4_XI, PBEAL_M4_KERNEL (Beal/pbeal_m4_theta.ml);                    *)
(* PBEAL_M4_DEL_RING_TAC (Beal/pbeal_m4_del_a.ml).                           *)
(*                                                                           *)
(* Proofs.                                                                   *)
(* PBEAL_M5_AINFP: the set on the right is a subring of the product ring     *)
(* (closed under the coordinatewise operations because A_inf is, with N + M  *)
(* for sums and products), so the subring it generates is itself; the        *)
(* hypotheses are not used. PBEAL_M5_AINFP_SUBSET: N = 0.                    *)
(* PBEAL_M5_AINFP_DOMAIN: p^N x p^M y = 0 in A_inf, PBEAL_M4_AINF_DOMAIN,    *)
(* and p^N is not a zero divisor of C_p. PBEAL_M5_AINFP_SHIFT: the shift     *)
(* commutes with multiplication by p^N.                                      *)
(* PBEAL_M5_ZTH_HOM: the operations are coordinatewise. PBEAL_M5_ZTH_SURJ,   *)
(* PBEAL_M5_ZBRK: a root system shifted by s. PBEAL_M5_ZTH_SURJP: p^N x is   *)
(* in the unit ball for some N; divide a preimage by p^N.                    *)
(* PBEAL_M5_ZTH_KERNEL: shift by -s to the slot 0, PBEAL_M4_KERNEL at k = 0, *)
(* shift back; the shift of xi_0 is xi_s. PBEAL_M5_ZTH_KERNELP: multiply by  *)
(* p^N, divide the quotient by p^N. PBEAL_M5_ZXI: the evaluations of xi_s    *)
(* are evaluations of the pbeal_xi p f k (PBEAL_M5_LIFT_ZXI_THETA), whose    *)
(* norms are in PBEAL_M4_XI; it is nonzero because its evaluation at s + 1   *)
(* has norm 1/p.                                                             *)
(* PBEAL_M5_XCONG_...: the quotients are written down; in                    *)
(* PBEAL_M5_XCONG_SYM, _TRANS, _ADD, _MUL the identities are checked by      *)
(* PBEAL_M4_DEL_RING_TAC.                                                    *)
(* PBEAL_M5_XCONG_ZTH: evaluate the identity at -s. PBEAL_M5_XCONG_INV:      *)
(* take d0 with theta_s(d0) = 1/theta_s(c) (PBEAL_M5_ZTH_SURJP); then        *)
(* 1 - c d0 = xi_s e (PBEAL_M5_ZTH_KERNELP) and d = d0 g with                *)
(* (1 - xi_s e) g = 1 - (xi_s e)^b (PBEAL_M5_LIFT_GEOM).                     *)
(* PBEAL_M5_XCONG_CANCEL: xi_s^j is not a zero divisor                       *)
(* (PBEAL_M5_AINFP_DOMAIN, PBEAL_M5_ZXI).                                    *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 53 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m5_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_m4_defs.ml";;
needs "Beal/pbeal_m5_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/pbeal_m4_roots.ml";;
needs "Beal/pbeal_m4_ainf.ml";;
needs "Beal/pbeal_m4_theta.ml";;

needs "Beal/pbeal_m4_del.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A_inf[1/p]: operations, carrier, domain, shifts.                          *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_AINFP_OPS = prove
 (`!p f. ring_0(pbeal_ainfp p f) = (\n. ring_0(pbeal_cp f)) /\
        ring_1(pbeal_ainfp p f) = (\n. ring_1(pbeal_cp f)) /\
        (!c. ring_neg (pbeal_ainfp p f) c =
             (\n. ring_neg (pbeal_cp f) (c n))) /\
        (!c d. ring_add (pbeal_ainfp p f) c d =
               (\n. ring_add (pbeal_cp f) (c n) (d n))) /\
        (!c d. ring_sub (pbeal_ainfp p f) c d =
               (\n. ring_sub (pbeal_cp f) (c n) (d n))) /\
        (!c d. ring_mul (pbeal_ainfp p f) c d =
               (\n. ring_mul (pbeal_cp f) (c n) (d n))) /\
        (!m. ring_of_num (pbeal_ainfp p f) m =
             (\n. ring_of_num (pbeal_cp f) m))`,
  REWRITE_TAC[pbeal_ainfp; CONJUNCT2 SUBRING_GENERATED;
              RING_SUB_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              PBEAL_M4_AINF_PROD]);;

let PBEAL_M5_AINFP_POW = prove
 (`!p f c m. ring_pow (pbeal_ainfp p f) c m =
             (\n. ring_pow (pbeal_cp f) (c n) m) /\
             ring_pow (pbeal_ainf p f) c m =
             (\n. ring_pow (pbeal_cp f) (c n) m)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; PBEAL_M5_AINFP_OPS; PBEAL_M4_AINF_OPS]);;

(* The entries of an element of A_inf[1/p] are in C_p (no hypothesis).       *)

let PBEAL_M5_LIFT_AINFP_ENTRY = prove
 (`!p f c n. c IN ring_carrier(pbeal_ainfp p f)
             ==> c n IN ring_carrier(pbeal_cp f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_ainfp] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
  SIMP_TAC[PBEAL_M4_AINF_PROD; IN_ELIM_THM]);;

(* A sequence equal in every coordinate to a member of A_inf is a member.    *)

let PBEAL_M5_LIFT_AINF_EQ = prove
 (`!p f (c:int->cp) d.
        d IN ring_carrier(pbeal_ainf p f) /\ (!n. c n = d n)
        ==> c IN ring_carrier(pbeal_ainf p f)`,
  ASM_SMT_TAC[PBEAL_M4_AINF_FUN_EQ]);;

let PBEAL_M5_AINFP = prove
 (`!p f. prime p /\ pbeal_pabs p f
        ==> ring_carrier(pbeal_ainfp p f) =
              {c | (!n. c n IN ring_carrier(pbeal_cp f)) /\
                   ?N. (\n. ring_mul (pbeal_cp f)
                              (ring_of_num (pbeal_cp f) (p EXP N)) (c n))
                       IN ring_carrier(pbeal_ainf p f)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_ainfp] THEN
  MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
  REWRITE_TAC[subring_of; PBEAL_M4_AINF_PROD; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN EXISTS_TAC `0` THEN PBEAL_M4_AINF_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN EXISTS_TAC `0` THEN PBEAL_M4_AINF_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int->cp` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `N:num` THEN
    MATCH_MP_TAC PBEAL_M5_LIFT_AINF_EQ THEN
    EXISTS_TAC
     `ring_neg (pbeal_ainf p f)
       (\n. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))
                     ((x:int->cp) n))` THEN
    ASM_SMT_TAC[RING_NEG; PBEAL_M4_AINF_OPS; RING_MUL_RNEG; RING_OF_NUM];
    ALL_TAC] THEN
  CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:int->cp`; `y:int->cp`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `M:num`))) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN EXISTS_TAC `N + M:num` THEN
  MATCH_MP_TAC PBEAL_M5_LIFT_AINF_EQ THENL
   [EXISTS_TAC
     `ring_add (pbeal_ainf p f)
       (ring_mul (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) (p EXP M))
         (\n. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))
                       ((x:int->cp) n)))
       (ring_mul (pbeal_ainf p f) (ring_of_num (pbeal_ainf p f) (p EXP N))
         (\n. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP M))
                       ((y:int->cp) n)))` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
    REWRITE_TAC[PBEAL_M4_AINF_OPS; EXP_ADD; RING_OF_NUM_MUL] THEN
    X_GEN_TAC `n:int` THEN PBEAL_M4_DEL_RING_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    EXISTS_TAC
     `ring_mul (pbeal_ainf p f)
         (\n. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))
                       ((x:int->cp) n))
         (\n. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP M))
                       ((y:int->cp) n))` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[PBEAL_M4_AINF_OPS; EXP_ADD; RING_OF_NUM_MUL] THEN
    X_GEN_TAC `n:int` THEN PBEAL_M4_DEL_RING_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM]]);;

let PBEAL_M5_AINFP_SUBSET = prove
 (`!p f. prime p /\ pbeal_pabs p f
        ==> ring_carrier(pbeal_ainf p f) SUBSET
            ring_carrier(pbeal_ainfp p f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PBEAL_M5_AINFP; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `c:int->cp` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PBEAL_M4_AINF_CARRIER]; DISCH_TAC] THEN
  EXISTS_TAC `0` THEN MATCH_MP_TAC PBEAL_M5_LIFT_AINF_EQ THEN
  EXISTS_TAC `c:int->cp` THEN
  ASM_SIMP_TAC[EXP; RING_OF_NUM_1; RING_MUL_LID]);;

let PBEAL_M5_AINFP_DOMAIN = prove
 (`!p f. prime p /\ pbeal_pabs p f ==> integral_domain(pbeal_ainfp p f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_AINF_CP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_CP_NUM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[integral_domain; PBEAL_M5_AINFP_OPS] THEN CONJ_TAC THENL
   [REWRITE_TAC[PBEAL_M4_AINF_FUN_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M5_AINFP; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int->cp`; `y:int->cp`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `M:num`))
     (ASSUME_TAC o BETA_RULE o GEN_REWRITE_RULE I [PBEAL_M4_AINF_FUN_EQ])))
  THEN
  SUBGOAL_THEN
   `!N. ring_of_num (pbeal_cp f) (p EXP N) IN ring_carrier(pbeal_cp f) /\
        ~(ring_of_num (pbeal_cp f) (p EXP N) = ring_0(pbeal_cp f))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM; EXP_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_M4_AINF_DOMAIN) THEN
  ASM_REWRITE_TAC[integral_domain] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\n:int. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))
                      ((x:int->cp) n)`;
    `\n:int. ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP M))
                      ((y:int->cp) n)`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[PBEAL_M4_AINF_OPS; PBEAL_M4_AINF_FUN_EQ] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:int` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
    PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]]);;

let PBEAL_M5_AINFP_SHIFT = prove
 (`!p f c (k:int).
        prime p /\ pbeal_pabs p f /\ c IN ring_carrier(pbeal_ainfp p f)
        ==> (\n. c(n + k)) IN ring_carrier(pbeal_ainfp p f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN ASM_SIMP_TAC[PBEAL_M5_AINFP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)) THEN
  EXISTS_TAC `N:num` THEN
  ASM_SMT_TAC[PBEAL_M4_THETA_MEMBER_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* A lemma of general use for the later files: A_inf inside A_inf[1/p].      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_LIFT_AINF_AINFP = prove
 (`!p f c. prime p /\ pbeal_pabs p f /\ c IN ring_carrier(pbeal_ainf p f)
          ==> c IN ring_carrier(pbeal_ainfp p f)`,
  MESON_TAC[PBEAL_M5_AINFP_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Integer slots: the tie with the natural slots of Beal/pbeal_m4_defs.ml.   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_ZTH_NUM = prove
 (`!k (c:int->cp). pbeal_zth (&k) c = pbeal_theta k c`,
  REWRITE_TAC[pbeal_zth; pbeal_theta]);;

let PBEAL_M5_ZBRK_NUM = prove
 (`!p f k t. pbeal_zbrk p f (&k) t = pbeal_brk p f k t`,
  REWRITE_TAC[pbeal_zbrk; pbeal_brk]);;

let PBEAL_M5_ZXI_NUM = prove
 (`!p f k. pbeal_zxi p f (&k) = pbeal_xi p f k`,
  REWRITE_TAC[pbeal_zxi; pbeal_xi; PBEAL_M5_ZBRK_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The evaluations theta_s.                                                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_ZTH_HOM = prove
 (`!p f s. prime p /\ pbeal_pabs p f
          ==> ring_homomorphism(pbeal_ainfp p f,pbeal_cp f) (pbeal_zth s) /\
              ring_homomorphism(pbeal_ainf p f,pbeal_cp f) (pbeal_zth s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; pbeal_zth;
              PBEAL_M5_AINFP_OPS; PBEAL_M4_AINF_OPS] THEN
  ASM_MESON_TAC[PBEAL_M5_LIFT_AINFP_ENTRY; PBEAL_M4_AINF_CARRIER]);;

let PBEAL_M5_ZTH_SURJ = prove
 (`!p f s x. prime p /\ pbeal_pabs p f /\
            x IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f x <= &1
            ==> ?c. c IN ring_carrier(pbeal_ainf p f) /\ pbeal_zth s c = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_RS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int->cp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n:int. (b:int->cp)(n + s)` THEN
  ASM_SMT_TAC[pbeal_zth; PBEAL_M4_THETA_MEMBER_RS;
    PBEAL_M4_THETA_RS_SHIFT]);;

(* Multiplication by a power of p brings an element of C_p into the unit     *)
(* ball; division of a member of A_inf by a power of p.                      *)

let PBEAL_M5_LIFT_PPOW = prove
 (`!p f N. prime p /\ pbeal_pabs p f
          ==> ring_of_num (pbeal_cp f) (p EXP N) IN ring_carrier(pbeal_cp f) /\
              ~(ring_of_num (pbeal_cp f) (p EXP N) = ring_0(pbeal_cp f)) /\
              ring_inv (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))
              IN ring_carrier(pbeal_cp f) /\
              ring_mul (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))
                (ring_inv (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N))) =
              ring_1(pbeal_cp f)`,
  ASM_SMT_TAC[PBEAL_M4_CP_NUM_EQ_0; PBEAL_M4_CP_FIELD; RING_OF_NUM; RING_INV;
    FIELD_MUL_RINV; EXP_EQ_0]);;

let PBEAL_M5_LIFT_SCALE_BALL = prove
 (`!p f x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
          ==> ?N. pbeal_cnorm f
                    (ring_mul (pbeal_cp f)
                       (ring_of_num (pbeal_cp f) (p EXP N)) x) <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_AINF_CP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= pbeal_cnorm f x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`inv(&p:real)`; `inv(pbeal_cnorm f x + &1)`]
    REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_NORM_MUL; RING_OF_NUM; PBEAL_M4_CP_NORM_PPOW] THEN
  REWRITE_TAC[REAL_INV_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(pbeal_cnorm f x + &1) * pbeal_cnorm f x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(pbeal_cnorm f x + &1) * (pbeal_cnorm f x + &1)` THEN
  ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_MUL_LINV]);;

let PBEAL_M5_LIFT_DIVP = prove
 (`!p f N q. prime p /\ pbeal_pabs p f /\ q IN ring_carrier(pbeal_ainf p f)
            ==> (\n. ring_mul (pbeal_cp f)
                       (ring_inv (pbeal_cp f)
                          (ring_of_num (pbeal_cp f) (p EXP N))) (q n))
                IN ring_carrier(pbeal_ainfp p f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_PPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pinv")))) THEN
  SUBGOAL_THEN `!n. (q:int->cp) n IN ring_carrier(pbeal_cp f)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PBEAL_M4_AINF_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M5_AINFP; IN_ELIM_THM; RING_MUL] THEN
  EXISTS_TAC `N:num` THEN MATCH_MP_TAC PBEAL_M5_LIFT_AINF_EQ THEN
  EXISTS_TAC `q:int->cp` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:int` THEN USE_THEN "pinv" MP_TAC THEN
  PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[]);;

let PBEAL_M5_ZTH_SURJP = prove
 (`!p f s x. prime p /\ pbeal_pabs p f /\ x IN ring_carrier(pbeal_cp f)
            ==> ?c. c IN ring_carrier(pbeal_ainfp p f) /\ pbeal_zth s c = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_SCALE_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_PPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pinv")))) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`;
                `ring_mul (pbeal_cp f)
                   (ring_of_num (pbeal_cp f) (p EXP N)) x`]
    PBEAL_M5_ZTH_SURJ) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:int->cp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\n. ring_mul (pbeal_cp f)
          (ring_inv (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N)))
          ((c0:int->cp) n)` THEN
  ASM_SIMP_TAC[PBEAL_M5_LIFT_DIVP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[pbeal_zth]) THEN
  ASM_REWRITE_TAC[pbeal_zth] THEN
  USE_THEN "pinv" MP_TAC THEN
  PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[]);;

let PBEAL_M5_ZTH_KERNEL = prove
 (`!p f s c.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainf p f) /\
        pbeal_zth s c = ring_0(pbeal_cp f)
        ==> ?q. q IN ring_carrier(pbeal_ainf p f) /\
                c = ring_mul (pbeal_ainf p f) (pbeal_zxi p f s) q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_zth] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `0`;
                `\n:int. (c:int->cp)(n + --s)`] PBEAL_M4_KERNEL) THEN
  ASM_REWRITE_TAC[pbeal_theta; INT_NEG_0; INT_ADD_LID] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_THETA_MEMBER_SHIFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q':int->cp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n:int. (q':int->cp)(n + s)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_THETA_MEMBER_SHIFT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PBEAL_M4_AINF_FUN_EQ]) THEN
  REWRITE_TAC[PBEAL_M4_AINF_OPS; pbeal_zxi; pbeal_zbrk;
              PBEAL_M4_THETA_XI_ENTRY; INT_ADD_RID] THEN
  ASM_SMT_TAC[]);;

(* xi_s is a member; the carrier of A_inf[1/p] as an implication.            *)

let PBEAL_M5_LIFT_ZXI_MEM = prove
 (`!p f s. prime p /\ pbeal_pabs p f
          ==> pbeal_zxi p f s IN ring_carrier(pbeal_ainf p f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_zxi] THEN
  ASM_SMT_TAC[RING_SUB; RING_OF_NUM; pbeal_zbrk; PBEAL_M4_THETA_MEMBER_RS;
    PBEAL_M4_THETA_RS_SHIFT; PBEAL_M4_THETA_PI]);;

let PBEAL_M5_LIFT_AINFP_SCALE = prove
 (`!p f c. prime p /\ pbeal_pabs p f /\ c IN ring_carrier(pbeal_ainfp p f)
          ==> (!n. c n IN ring_carrier(pbeal_cp f)) /\
              ?N. (\n. ring_mul (pbeal_cp f)
                         (ring_of_num (pbeal_cp f) (p EXP N)) (c n))
                  IN ring_carrier(pbeal_ainf p f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN ASM_SIMP_TAC[PBEAL_M5_AINFP; IN_ELIM_THM]);;

let PBEAL_M5_ZTH_KERNELP = prove
 (`!p f s c.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_zth s c = ring_0(pbeal_cp f)
        ==> ?q. q IN ring_carrier(pbeal_ainfp p f) /\
                c = ring_mul (pbeal_ainfp p f) (pbeal_zxi p f s) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_AINFP_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)) THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_PPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pinv")))) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`;
                `\n:int. ring_mul (pbeal_cp f)
                           (ring_of_num (pbeal_cp f) (p EXP N))
                           ((c:int->cp) n)`]
    PBEAL_M5_ZTH_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[pbeal_zth]) THEN
    ASM_SIMP_TAC[pbeal_zth; RING_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int->cp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\n. ring_mul (pbeal_cp f)
          (ring_inv (pbeal_cp f) (ring_of_num (pbeal_cp f) (p EXP N)))
          ((q:int->cp) n)` THEN
  ASM_SIMP_TAC[PBEAL_M5_LIFT_DIVP] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PBEAL_M4_AINF_FUN_EQ]) THEN
  REWRITE_TAC[PBEAL_M4_AINF_OPS; PBEAL_M5_AINFP_OPS] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [PBEAL_M4_AINF_FUN_EQ] THEN X_GEN_TAC `n:int` THEN
  BETA_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
  SUBGOAL_THEN
   `(q:int->cp) n IN ring_carrier(pbeal_cp f) /\
    pbeal_zxi p f s n IN ring_carrier(pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PBEAL_M4_AINF_CARRIER THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[PBEAL_M5_LIFT_ZXI_MEM];
    ALL_TAC] THEN
  USE_THEN "pinv" MP_TAC THEN
  PBEAL_M4_DEL_RING_TAC THEN ASM_REWRITE_TAC[]);;

let PBEAL_M5_ZBRK = prove
 (`!p f s t.
        prime p /\ pbeal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\ f t <= &1
        ==> pbeal_zbrk p f s t IN ring_carrier(pbeal_ainf p f) /\
            pbeal_zth s (pbeal_zbrk p f s t) = pbeal_cemb f t`,
  ASM_SMT_TAC[PBEAL_M4_ROOTS; pbeal_zth; pbeal_zbrk; PBEAL_M4_THETA_MEMBER_RS;
    PBEAL_M4_THETA_RS_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* The generators xi_s.                                                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_LIFT_ZXI_ENTRY = prove
 (`!p f s n. pbeal_zxi p f s n =
             ring_sub (pbeal_cp f) (ring_of_num (pbeal_cp f) p)
                      (pbeal_roots p f (Cx(&p)) (n + s))`,
  REWRITE_TAC[pbeal_zxi; PBEAL_M4_AINF_OPS; pbeal_zbrk]);;

(* The entries of xi_s are those of the pbeal_xi p f k: below the slot s     *)
(* an entry of xi_0, above it the entry 0 of some xi_m.                      *)

let PBEAL_M5_LIFT_ZXI_THETA = prove
 (`!p f s s' m.
        (s' = s + &m
         ==> pbeal_zth s' (pbeal_zxi p f s) =
             pbeal_theta m (pbeal_xi p f 0)) /\
        (s = s' + &m
         ==> pbeal_zth s' (pbeal_zxi p f s) =
             pbeal_theta 0 (pbeal_xi p f m))`,
  ASM_SMT_TAC[pbeal_zth; pbeal_theta; PBEAL_M5_LIFT_ZXI_ENTRY;
    PBEAL_M4_THETA_XI_ENTRY]);;

let PBEAL_M5_ZXI = prove
 (`!p f s. prime p /\ pbeal_pabs p f
          ==> pbeal_zxi p f s IN ring_carrier(pbeal_ainf p f) /\
              pbeal_zth s (pbeal_zxi p f s) = ring_0(pbeal_cp f) /\
              ~(pbeal_zxi p f s = ring_0(pbeal_ainf p f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PBEAL_M5_LIFT_ZXI_MEM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PBEAL_M5_LIFT_ZXI_THETA; PBEAL_M4_XI];
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `0`; `1`] PBEAL_M4_XI) THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
    MP_TAC(CONJUNCT1(SPECL
     [`p:num`; `f:complex->real`; `s:int`; `s + &1:int`; `1`]
      PBEAL_M5_LIFT_ZXI_THETA)) THEN
    ASM_SMT_TAC[pbeal_zth; PBEAL_M4_AINF_OPS; PBEAL_M4_CP_NORM_0;
      PBEAL_M4_CP_PRIME_REAL]]);;

(* ------------------------------------------------------------------------- *)
(* Congruences modulo xi_s^b in A_inf[1/p].                                  *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_LIFT_ZXI_IN = prove
 (`!p f s b. prime p /\ pbeal_pabs p f
            ==> pbeal_zxi p f s IN ring_carrier(pbeal_ainfp p f) /\
                ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) b
                IN ring_carrier(pbeal_ainfp p f)`,
  ASM_SMT_TAC[PBEAL_M5_AINFP_SUBSET; PBEAL_M5_ZXI; RING_POW]);;

(* The equations between elements of A_inf[1/p] among the assumptions, as    *)
(* antecedents of the goal (for PBEAL_M4_DEL_RING_TAC).                      *)

let PBEAL_M5_LIFT_EQS_TAC : tactic =
  let ty = `:int->cp` in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
   (fun th -> is_eq(concl th) && type_of(lhand(concl th)) = ty)));;

let PBEAL_M5_XCONG_REFL = prove
 (`!p f s b c.
        prime p /\ pbeal_pabs p f /\ c IN ring_carrier(pbeal_ainfp p f)
        ==> pbeal_xcong p f s b c c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_xcong] THEN
  EXISTS_TAC `ring_0(pbeal_ainfp p f)` THEN
  ASM_SIMP_TAC[RING_0; RING_SUB_REFL; RING_MUL_RZERO; PBEAL_M5_LIFT_ZXI_IN]);;

let PBEAL_M5_XCONG_SYM = prove
 (`!p f s b c c'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_xcong p f s b c c'
        ==> pbeal_xcong p f s b c' c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_xcong] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_neg (pbeal_ainfp p f) q` THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC);;

let PBEAL_M5_XCONG_TRANS = prove
 (`!p f s b c c' c''.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        c'' IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_xcong p f s b c c' /\ pbeal_xcong p f s b c' c''
        ==> pbeal_xcong p f s b c c''`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_xcong] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q2:int->cp` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q1:int->cp` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `b:num`]
    PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_add (pbeal_ainfp p f) q1 q2` THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC);;

let PBEAL_M5_XCONG_ADD = prove
 (`!p f s b c c' d d'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        d IN ring_carrier(pbeal_ainfp p f) /\
        d' IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_xcong p f s b c c' /\ pbeal_xcong p f s b d d'
        ==> pbeal_xcong p f s b (ring_add (pbeal_ainfp p f) c d)
                                (ring_add (pbeal_ainfp p f) c' d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_xcong] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q2:int->cp` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q1:int->cp` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `b:num`]
    PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_add (pbeal_ainfp p f) q1 q2` THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC);;

let PBEAL_M5_XCONG_MUL = prove
 (`!p f s b c c' d d'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        d IN ring_carrier(pbeal_ainfp p f) /\
        d' IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_xcong p f s b c c' /\ pbeal_xcong p f s b d d'
        ==> pbeal_xcong p f s b (ring_mul (pbeal_ainfp p f) c d)
                                (ring_mul (pbeal_ainfp p f) c' d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_xcong] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q2:int->cp` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q1:int->cp` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `b:num`]
    PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_add (pbeal_ainfp p f)
                (ring_mul (pbeal_ainfp p f) q1 d)
                (ring_mul (pbeal_ainfp p f) c' q2)` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC);;

let PBEAL_M5_XCONG_ZTH = prove
 (`!p f s b c c'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        1 <= b /\ pbeal_xcong p f s b c c'
        ==> pbeal_zth s c = pbeal_zth s c'`,
  ASM_SMT_TAC[pbeal_xcong; pbeal_zth; PBEAL_M5_LIFT_AINFP_ENTRY;
    PBEAL_M5_AINFP_OPS; PBEAL_M5_AINFP_POW; PBEAL_M5_ZXI; RING_POW_ZERO;
    RING_MUL_LZERO; RING_SUB_EQ_0]);;

(* In any ring 1 - u divides 1 - u^b (the geometric sum).                    *)

let PBEAL_M5_LIFT_GEOM = prove
 (`!r (u:A) b.
        u IN ring_carrier r
        ==> ?g. g IN ring_carrier r /\
                ring_mul r (ring_sub r (ring_1 r) u) g =
                ring_sub r (ring_1 r) (ring_pow r u b)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 r:A` THEN REWRITE_TAC[ring_pow; RING_0] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB; RING_1; RING_SUB_REFL];
    FIRST_X_ASSUM(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_add r g (ring_pow r u b):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW] THEN REWRITE_TAC[ring_pow] THEN
    MP_TAC(ISPECL [`r:A ring`; `u:A`; `b:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    SPEC_TAC(`ring_pow r (u:A) b`,`w:A`) THEN GEN_TAC THEN
    DISCH_TAC THEN DISCH_TAC THEN RING_TAC]);;

let PBEAL_M5_XCONG_INV = prove
 (`!p f s b c.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        ~(pbeal_zth s c = ring_0(pbeal_cp f))
        ==> ?d. d IN ring_carrier(pbeal_ainfp p f) /\
                pbeal_xcong p f s b (ring_mul (pbeal_ainfp p f) c d)
                                    (ring_1(pbeal_ainfp p f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_CP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `pbeal_zth s c IN ring_carrier(pbeal_cp f)` ASSUME_TAC THENL
   [REWRITE_TAC[pbeal_zth] THEN ASM_SIMP_TAC[PBEAL_M5_LIFT_AINFP_ENTRY];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`;
                `ring_inv (pbeal_cp f) (pbeal_zth s c)`]
    PBEAL_M5_ZTH_SURJP) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:int->cp` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`;
                `ring_sub (pbeal_ainfp p f) (ring_1(pbeal_ainfp p f))
                          (ring_mul (pbeal_ainfp p f) c d0)`]
    PBEAL_M5_ZTH_KERNELP) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_1; RING_MUL; PBEAL_M5_AINFP_OPS; pbeal_zth;
     FIELD_MUL_RINV; RING_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int->cp` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`pbeal_ainfp p f`;
                 `ring_mul (pbeal_ainfp p f) (pbeal_zxi p f s) e`; `b:num`]
    PBEAL_M5_LIFT_GEOM) THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int->cp` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul (pbeal_ainfp p f) d0 g` THEN
  ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[pbeal_xcong] THEN
  EXISTS_TAC `ring_neg (pbeal_ainfp p f)
                (ring_pow (pbeal_ainfp p f) e b)` THEN
  ASM_SIMP_TAC[RING_NEG; RING_POW] THEN
  MP_TAC(ISPECL [`pbeal_ainfp p f`; `e:int->cp`; `b:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC);;

let PBEAL_M5_XCONG_CANCEL = prove
 (`!p f s b j c c'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_xcong p f s (b + j)
          (ring_mul (pbeal_ainfp p f)
             (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) j) c)
          (ring_mul (pbeal_ainfp p f)
             (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) j) c')
        ==> pbeal_xcong p f s b c c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_xcong] THEN STRIP_TAC THEN
  EXISTS_TAC `q:int->cp` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL PBEAL_M5_AINFP_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M5_LIFT_ZXI_IN) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `j:num`]
    PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`pbeal_ainfp p f`;
    `ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) j`;
    `ring_sub (pbeal_ainfp p f) (ring_sub (pbeal_ainfp p f) c c')
       (ring_mul (pbeal_ainfp p f)
          (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) b) q)`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0;
               RING_SUB_EQ_0] THEN
  SUBGOAL_THEN `~(pbeal_zxi p f s = ring_0(pbeal_ainfp p f))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [ASM_SMT_TAC[PBEAL_M5_ZXI; PBEAL_M5_AINFP_OPS; PBEAL_M4_AINF_OPS];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN PBEAL_M4_DEL_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Further rules for the congruences: negatives; congruence modulo           *)
(* xi_s is equality of the evaluations; the layer j: xi_s^j z modulo         *)
(* xi_s^(j+1) is determined by theta_s(z), and determines it.                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M5_LIFT_XCONG_NEG = prove
 (`!p f s b c c'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f) /\
        pbeal_xcong p f s b c c'
        ==> pbeal_xcong p f s b (ring_neg (pbeal_ainfp p f) c)
                                (ring_neg (pbeal_ainfp p f) c')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pbeal_xcong] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `b:num`]
    PBEAL_M5_LIFT_ZXI_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_neg (pbeal_ainfp p f) q` THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC);;

let PBEAL_M5_LIFT_XCONG_1 = prove
 (`!p f s c c'.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier(pbeal_ainfp p f) /\
        c' IN ring_carrier(pbeal_ainfp p f)
        ==> (pbeal_xcong p f s 1 c c' <=> pbeal_zth s c = pbeal_zth s c')`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC PBEAL_M5_XCONG_ZTH THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `f:complex->real`; `1`] THEN
    ASM_REWRITE_TAC[LE_REFL];
    DISCH_TAC THEN REWRITE_TAC[pbeal_xcong] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `1`]
      PBEAL_M5_LIFT_ZXI_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_1] THEN
    MATCH_MP_TAC PBEAL_M5_ZTH_KERNELP THEN ASM_SMT_TAC[RING_SUB; pbeal_zth;
      PBEAL_M5_AINFP_OPS; RING_SUB_REFL]]);;

let PBEAL_M5_LIFT_XCONG_LAYER = prove
 (`!p f s j z z'.
        prime p /\ pbeal_pabs p f /\
        z IN ring_carrier(pbeal_ainfp p f) /\
        z' IN ring_carrier(pbeal_ainfp p f)
        ==> (pbeal_xcong p f s (j + 1)
               (ring_mul (pbeal_ainfp p f)
                  (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) j) z)
               (ring_mul (pbeal_ainfp p f)
                  (ring_pow (pbeal_ainfp p f) (pbeal_zxi p f s) j) z') <=>
             pbeal_zth s z = pbeal_zth s z')`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM PBEAL_M5_LIFT_XCONG_1] THEN EQ_TAC THENL
   [ASM_SMT_TAC[PBEAL_M5_XCONG_CANCEL];
    REWRITE_TAC[pbeal_xcong] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:int`; `j:num`]
      PBEAL_M5_LIFT_ZXI_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int->cp` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    PBEAL_M5_LIFT_EQS_TAC THEN PBEAL_M4_DEL_RING_TAC]);;

(* ========================================================================= *)
(* p-adic squares, the Hilbert symbol on square classes and the traces of    *)
(* quaternions of norm 1: lemmas used in koenigsmann.ml and zpdioph.ml.      *)
(*                                                                           *)
(* For nonzero integers a, b let H_{a,b} be the quaternion algebra over Q    *)
(* with norm x1^2 - a x2^2 - b x3^2 + ab x4^2.                               *)
(* - padic_square p c: the nonzero integer c is a p-adic square. The         *)
(*   Hilbert symbol is non-degenerate on square classes                      *)
(*   (HILBERT_ONE_CHARACTER, HILBERT_TWO_CHARACTERS).                        *)
(* - Local zeros of <a, b, -t> and <c, d, t> combine to a local zero of      *)
(*   <a, b, c, d> (QUATERNARY_LOCAL_COMBINE), and an isotropic ternary form  *)
(*   over Q represents every rational (TERNARY_ISOTROPIC_UNIVERSAL).         *)
(* - If H_{a,b} ramifies at p, the trace of every rational element of norm   *)
(*   1 is p-integral (QUATERNION_TRACE_INTEGRAL): a trace t with             *)
(*   v_p(t) < 0 would make t^2 - 4 a p-adic square, and H_{a,b} would split  *)
(*   at p.                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 78 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/hasseminkowski.ml";;
needs "Elliptic/mrdp.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_poonenq_iface = !the_interface;;
let ellport_poonenq_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* p-adic squares among nonzero integers.                                    *)
(* ------------------------------------------------------------------------- *)

let padic_square = new_definition
 `padic_square p (c:int) <=>
        ?m u. c = &p pow (2 * m) * u /\ ~(&p divides u) /\
              (if p = 2 then (u == &1) (mod &8)
               else ?x. (u == x pow 2) (mod &p))`;;

(* ------------------------------------------------------------------------- *)
(* p-adic squares and the Hilbert symbol on square classes.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Elementary values of the Hilbert symbol.                                  *)
(* ------------------------------------------------------------------------- *)

let SZH_HILBERT_CASES = prove
 (`!p a b. hilbert_symbol p a b = &1 \/ hilbert_symbol p a b = --(&1)`,
  ASM_SMT_TAC[hilbert_symbol]);;

let HILBERT_SYMBOL_NEG_SELF = prove
 (`!p a. prime p /\ ~(a = &0) ==> hilbert_symbol p a (--a) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[STL_HILBERT_SYMBOL_EQ_1] THEN
  X_GEN_TAC `k:num` THEN
  MAP_EVERY EXISTS_TAC [`&1:int`; `&1:int`; `&0:int`] THEN
  ASM_SMT_TAC[SHO_PRIME_NDIV1; INT_DIVIDES_0]);;

let SZH_HILBERT_ONE = prove
 (`!p w. prime p ==> hilbert_symbol p (&1) w = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[STL_HILBERT_SYMBOL_EQ_1] THEN
  X_GEN_TAC `k:num` THEN
  MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `&1:int`] THEN
  ASM_SMT_TAC[SHO_PRIME_NDIV1; INT_DIVIDES_0]);;

let SZH_HILBERT_LMUL = prove
 (`!p s t w. prime p /\ ~(s = &0) /\ ~(t = &0) /\ ~(w = &0)
             ==> hilbert_symbol p (s * t) w =
                 hilbert_symbol p s w * hilbert_symbol p t w`,
  ASM_SMT_TAC[HILBERT_SYMBOL_SYM; HILBERT_SYMBOL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* p-adic squares: the explicit criterion for p^e w with w a unit, the      *)
(* Hilbert symbol of a square, and invariance under square factors.          *)
(* ------------------------------------------------------------------------- *)

let SZH_PADIC_SQUARE_PPOW = prove
 (`!p e w. prime p /\ ~(&p divides w)
           ==> (padic_square p (&p pow e * w) <=>
                EVEN e /\
                (if p = 2 then (w == &1) (mod &8)
                 else ?x. (w == x pow 2) (mod &p)))`,
  ASM_SMT_TAC[padic_square; INT_PPOW_UNIQUE; EVEN_EXISTS]);;

let PADIC_SQUARE_HILBERT = prove
 (`!p u w. prime p /\ padic_square p u /\ ~(w = &0)
          ==> hilbert_symbol p u w = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_square] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `v:int`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `&p pow (2 * m) * v:int = (&p pow m) pow 2 * v`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_POW; MULT_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[HILBERT_SYMBOL_MUL_SQUARE; INT_POW_EQ_0; INT_OF_NUM_EQ;
               PRIME_IMP_NZ] THEN
  REWRITE_TAC[STL_HILBERT_SYMBOL_EQ_1] THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN `?r:int. (r pow 2 == v) (mod (&p pow k))` MP_TAC THENL
   [ASM_SMT_TAC[SQUARE_LIFT_TWO; SQUARE_LIFT_ODD; INT_CONG_SYM];
    DISCH_THEN(X_CHOOSE_THEN `r:int` MP_TAC) THEN
    REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`; `r:int`] THEN
    ASM_SIMP_TAC[SHO_PRIME_NDIV1; int_divides] THEN
    EXISTS_TAC `--d:int` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING]);;

let HILBERT_RAMIFIED_NONSQUARE = prove
 (`!p a b. prime p /\ ~(a = &0) /\ ~(b = &0) /\
          hilbert_symbol p a b = --(&1)
          ==> ~padic_square p (--(a * b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `--(a * b):int`; `a:int`] PADIC_SQUARE_HILBERT) THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[HILBERT_SYMBOL_SYM] THEN
  ASM_SIMP_TAC[INT_ARITH `--(a * b):int = --a * b`; HILBERT_SYMBOL_MUL;
    INT_NEG_EQ_0; HILBERT_SYMBOL_NEG_SELF] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SZH_UNIT_SQUARE_MUL = prove
 (`!p y w. prime p /\ ~(&p divides y)
           ==> ((?x. (y pow 2 * w == x pow 2) (mod &p)) <=>
                (?x. (w == x pow 2) (mod &p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?z:int. (y * z == &1) (mod &p)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_SOLVE THEN ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THENL
   [EXISTS_TAC `z * x:int` THEN
    MP_TAC(SPECL [`y:int`; `z:int`; `w:int`; `x:int`; `&p:int`]
     (INTEGER_RULE
       `!a b c e n:int. (a * b == &1) (mod n) /\
                        (a pow 2 * c == e pow 2) (mod n)
                        ==> (c == (b * e) pow 2) (mod n)`)) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `y * x:int` THEN
    MP_TAC(SPECL [`y:int`; `w:int`; `x:int`; `&p:int`]
     (INTEGER_RULE
       `!a c e n:int. (c == e pow 2) (mod n)
                      ==> (a pow 2 * c == (a * e) pow 2) (mod n)`)) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_SQUARE_MUL_SQUARE = prove
 (`!p x c. prime p /\ ~(x = &0) /\ ~(c = &0)
          ==> (padic_square p (x pow 2 * c) <=> padic_square p c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:int`] INT_PPOW_EXTRACT) THEN
  MP_TAC(SPECL [`p:num`; `c:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `w:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `y:int`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&p pow j * y) pow 2 * &p pow n * w:int =
                &p pow (2 * j + n) * (y pow 2 * w)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_ADD; INT_POW_MUL; INT_POW_POW;
      ARITH_RULE `(j:num) * 2 = 2 * j`; INT_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (y pow 2 * w:int))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME; INT_POW_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[SZH_PADIC_SQUARE_PPOW; EVEN_ADD; EVEN_DOUBLE] THEN
  AP_TERM_TAC THEN ASM_CASES_TAC `p = 2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPEC `y:int` INT_ODD_SQUARE_MOD8) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(y:int) pow 2`,`a:int`) THEN
    MP_TAC(SPECL [`w:int`; `&8:int`]
     (INTEGER_RULE
       `!c n a:int. (a == &1) (mod n)
                    ==> ((a * c == &1) (mod n) <=> (c == &1) (mod n))`)) THEN
    SIMP_TAC[];
    MATCH_MP_TAC SZH_UNIT_SQUARE_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* One character: a non-square u has (t,u) = -1 for some t. Write            *)
(* u = p^m v. At odd p: t a non-residue if m is odd, t = p otherwise. At 2:  *)
(* t = 5 if m is odd, otherwise t = 2 if v = 1 (mod 4) and t = -1 if not.    *)
(* ------------------------------------------------------------------------- *)

let SZH_NONRESIDUE = prove
 (`!p. prime p /\ ~(p = 2)
       ==> ?n:int. ~(&p divides n) /\ ~(?x. (x pow 2 == n) (mod &p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` QUADRATIC_NONRESIDUE_EXISTS) THEN
  ASM_SMT_TAC[PRIME_GE_2; num_divides; INT_OF_NUM_POWER_RESIDUE;
    PRIME_COPRIME_EQ]);;

let SZH_TWO_NUMERALS = prove
 (`(&5:int == &1) (mod &4) /\ ~((&5:int == &1) (mod &8)) /\
   ~((&5:int == --(&1)) (mod &8)) /\ ~((--(&1):int == &1) (mod &4)) /\
   ~(&2:int divides &5) /\ ~(&2:int divides &1) /\
   ~(&2:int divides --(&1))`,
  REWRITE_TAC[GSYM INT_REM_EQ; GSYM INT_REM_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SZH_ONE_CHAR_TWO = prove
 (`!m v. ~(&2 divides v) /\ ~(EVEN m /\ (v == &1) (mod &8))
         ==> ?t. ~(t = &0) /\ hilbert_symbol 2 t (&2 pow m * v) = --(&1)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `EVEN m` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `(v:int == &1) (mod &4)` THENL
     [EXISTS_TAC `&2:int` THEN REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
      MP_TAC(SPECL [`&2:int`; `&2 pow m * v:int`; `1`; `m:num`;
                    `&1:int`; `v:int`] HILBERT_SYMBOL_TWO) THEN
      ASM_SMT_TAC[SZH_TWO_NUMERALS; INT_POW_ONE; SHT_REM8_CONG];
      EXISTS_TAC `--(&1):int` THEN CONV_TAC INT_REDUCE_CONV THEN
      MP_TAC(SPECL [`--(&1):int`; `&2 pow m * v:int`; `0`; `m:num`;
                    `--(&1):int`; `v:int`] HILBERT_SYMBOL_TWO) THEN
      ASM_SMT_TAC[INT_MUL_LID; SZH_TWO_NUMERALS; INT_CONG_REFL;
        INT_POW_ONE]];
    EXISTS_TAC `&5:int` THEN CONV_TAC INT_REDUCE_CONV THEN
    MP_TAC(SPECL [`&5:int`; `&2 pow m * v:int`; `0`; `m:num`;
                  `&5:int`; `v:int`] HILBERT_SYMBOL_TWO) THEN
    ASM_SMT_TAC[SZH_TWO_NUMERALS; INT_POW_NEG;
      INT_POW_ONE]]);;

let SZH_ONE_CHAR_ODD = prove
 (`!p m v. prime p /\ ~(p = 2) /\ ~(&p divides v) /\
           ~(EVEN m /\ (?x. (v == x pow 2) (mod &p)))
           ==> ?t. ~(t = &0) /\ hilbert_symbol p t (&p pow m * v) = --(&1)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `EVEN m` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `~(?x:int. (x pow 2 == v) (mod &p))` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[INT_CONG_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `&p:int` THEN ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ] THEN
    MP_TAC(SPECL [`p:num`; `&p:int`; `&p pow m * v:int`; `1`; `m:num`;
                  `&1:int`; `v:int`] HILBERT_SYMBOL_ODD) THEN
    ASM_SIMP_TAC[INT_POW_1; INT_MUL_RID; SHO_PRIME_NDIV1] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[SHO_JACOBI_SQUARE; INT_JACOBI_1; INT_POW_NEG; EVEN_MULT;
                 INT_POW_ONE; INT_OF_NUM_EQ; PRIME_IMP_NZ] THEN
    CONV_TAC INT_REDUCE_CONV;
    MP_TAC(SPEC `p:num` SZH_NONRESIDUE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:int` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `n:int`; `&p pow m * v:int`; `0`; `m:num`;
                  `n:int`; `v:int`] HILBERT_SYMBOL_ODD) THEN
    ASM_SMT_TAC[SHO_JACOBI_SQUARE; INT_POW_NEG; INT_POW_ONE]]);;

let HILBERT_ONE_CHARACTER = prove
 (`!p u. prime p /\ ~(u = &0) /\ ~padic_square p u
        ==> ?t. ~(t = &0) /\ hilbert_symbol p t u = --(&1)`,
  ASM_SMT_TAC[INT_PPOW_EXTRACT; SZH_PADIC_SQUARE_PPOW;
    SZH_ONE_CHAR_TWO; SZH_ONE_CHAR_ODD]);;

(* ------------------------------------------------------------------------- *)
(* Two characters. From t1 with (t1,u) = -1 and t2 with (t2,uv) = -1 one of  *)
(* t1, t2, t1 t2 has the signs (-1,1); symmetrically for (1,-1). Then 1,     *)
(* t_u, t_v and t_u t_v give all four sign pairs.                            *)
(* ------------------------------------------------------------------------- *)

let SZH_TWO_STEP = prove
 (`!p u v t1 t2.
        prime p /\ ~(u = &0) /\ ~(v = &0) /\
        ~(t1 = &0) /\ hilbert_symbol p t1 u = --(&1) /\
        ~(t2 = &0) /\
        hilbert_symbol p t2 u * hilbert_symbol p t2 v = --(&1)
        ==> ?t. ~(t = &0) /\ hilbert_symbol p t u = --(&1) /\
                hilbert_symbol p t v = &1`,
  ASM_SMT_TAC[SZH_HILBERT_CASES; SZH_HILBERT_LMUL; INT_ENTIRE]);;

let HILBERT_TWO_CHARACTERS = prove
 (`!p u v e f.
        prime p /\ ~(u = &0) /\ ~(v = &0) /\
        ~padic_square p u /\ ~padic_square p v /\ ~padic_square p (u * v) /\
        (e = &1 \/ e = --(&1)) /\ (f = &1 \/ f = --(&1))
        ==> ?t. ~(t = &0) /\ hilbert_symbol p t u = e /\
                hilbert_symbol p t v = f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL HILBERT_ONE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `v:int`] HILBERT_ONE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `u * v:int`] HILBERT_ONE_CHARACTER) THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `hilbert_symbol p t2 u * hilbert_symbol p t2 v = --(&1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hilbert_symbol p t2 (u * v) = --(&1)` THEN
    ASM_SIMP_TAC[HILBERT_SYMBOL_MUL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SZH_TWO_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tu:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `v:int`; `u:int`; `s1:int`; `t2:int`]
    SZH_TWO_STEP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tv:int` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC)) THEN
  FIRST (map (fun t -> EXISTS_TAC t THEN
    ASM_SIMP_TAC[SZH_HILBERT_LMUL; SZH_HILBERT_ONE; INT_ENTIRE;
                 INT_OF_NUM_EQ; ARITH_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN NO_TAC)
    [`&1:int`; `tu:int`; `tv:int`; `tu * tv:int`]));;

(* ------------------------------------------------------------------------- *)
(* Non-squares: p^e w with w a unit is not a p-adic square if e is odd, or   *)
(* w is a non-residue (p odd), or w is not 1 mod 8 (p = 2).                  *)
(* ------------------------------------------------------------------------- *)

let SZG_NONSQ_CORE = prove
 (`!p:num e:num w:int.
        prime p /\ ~(&p divides w) /\
        (ODD e \/ ~(p = 2) /\ ~(?x. (w == x pow 2) (mod &p)) \/
         p = 2 /\ ~((w == &1) (mod &8)))
        ==> ~(&p pow e * w = &0) /\ ~padic_square p (&p pow e * w)`,
  ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0; PRIME_IMP_NZ; INT_DIVIDES_0;
    padic_square; INT_PPOW_UNIQUE;
    ODD_MULT]);;

(* ------------------------------------------------------------------------- *)
(* Local isotropy of quaternary forms <a, b, c, d>.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Combining two ternary zeros.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* First t = m^2 t0 with p^2 not dividing t0, and the ternary hypotheses     *)
(* pass from t to t0 (SHC_LOCAL_TRANSFER). Then every primitive zero         *)
(* (x,y,z) modulo p^K, K >= 2, of <a, b, -t0> or <c, d, t0> has x, y not     *)
(* both divisible by p (SZL_BINARY_PRIM). For zeros (x,y,z) of <a, b, -t0>   *)
(* and (x',y',z') of <c, d, t0> with z = p^e u, z' = p^(e+f) u' (u, u' prime *)
(* to p), the vector (x u' p^f, y u' p^f, x' u, y' u) is a primitive zero    *)
(* of <a, b, c, d> modulo p^K (SZL_CORE); the case e > e' is symmetric       *)
(* (SZL_SWAP), and z = 0 or z' = 0 gives a zero padded with zeros (SZL_PAD). *)
(* ------------------------------------------------------------------------- *)

let SZL_SQ_PART = prove
 (`!p t:int.
        prime p /\ ~(t = &0)
        ==> ?m t0. t = (&p pow m) pow 2 * t0 /\ ~(&p pow 2 divides t0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `t:int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `u:int`] THEN STRIP_TAC THEN
  EXISTS_TAC `n DIV 2` THEN EXISTS_TAC `&p pow (n MOD 2) * u:int` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[INT_POW_POW; INT_POW_ADD];
    ALL_TAC] THEN
  MP_TAC(ARITH_RULE `n MOD 2 = 0 \/ n MOD 2 = 1`) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[INT_POW; INT_POW_1; INT_MUL_LID; INT_POW_2] THENL
   [UNDISCH_TAC `~(&p divides (u:int))` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE
     `!q w:int. q * q divides w ==> q divides w`);
    ASM_SMT_TAC[INT_DIVIDES_LMUL2_EQ; PRIME_IMP_NZ]]);;

let SZL_TERNARY_SCALE = prove
 (`!p a:int b:int s:int s0:int m:int.
        prime p /\ ~(m = &0) /\ s = m pow 2 * s0 /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (a * x pow 2 + b * y pow 2 + s * z pow 2))
        ==> (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                         &p pow k divides
                         (a * x pow 2 + b * y pow 2 + s0 * z pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`p:num`;
    `\x:int y:int z:int. a * x pow 2 + b * y pow 2 + s * z pow 2`;
    `\x:int y:int z:int. a * x pow 2 + b * y pow 2 + s0 * z pow 2`;
    `&1:int`; `&1:int`; `m:int`; `&1:int`] SHC_LOCAL_TRANSFER)) THEN
  ASM_SMT_TAC[]);;

let SZL_BINARY_PRIM = prove
 (`!p K a:int b:int s:int x:int y:int z:int.
        prime p /\ ~(&p pow 2 divides s) /\ 2 <= K /\
        ~(&p divides x /\ &p divides y /\ &p divides z) /\
        &p pow K divides (a * x pow 2 + b * y pow 2 + s * z pow 2)
        ==> ~(&p divides x /\ &p divides y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&p divides (z:int))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(&p pow 2 divides (s:int))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `(z:int) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!q n u v w c a b:int.
        q divides u /\ q divides v /\ q pow 2 divides n /\
        n divides (a * u pow 2 + b * v pow 2 + c * w pow 2)
        ==> q pow 2 divides (w pow 2 * c)`) THEN
    ASM_SMT_TAC[INT_DIVIDES_POW_LE_IMP];
    ASM_SIMP_TAC[INT_COPRIME_LPOW; INT_COPRIME_RPOW; INT_PRIME_COPRIME_EQ;
                 INT_PRIME]]);;

let SZL_CORE = prove
 (`!p K a:int b:int c:int d:int s:int s':int x:int y:int z:int
    x':int y':int z':int e f u:int u':int.
        prime p /\ s + s' = &0 /\ ~(&p divides u) /\
        ~(&p divides x' /\ &p divides y') /\
        z = &p pow e * u /\ z' = &p pow (e + f) * u' /\
        &p pow K divides (a * x pow 2 + b * y pow 2 + s * z pow 2) /\
        &p pow K divides (c * x' pow 2 + d * y' pow 2 + s' * z' pow 2)
        ==> ?X Y Z W. ~(&p divides X /\ &p divides Y /\ &p divides Z /\
                        &p divides W) /\
                      &p pow K divides
                      (a * X pow 2 + b * Y pow 2 + c * Z pow 2 +
                       d * W pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `A:int` o REWRITE_RULE[int_divides])
                      (X_CHOOSE_TAC `B:int` o
                       REWRITE_RULE[int_divides])))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`x * u' * (&p:int) pow f`; `y * u' * (&p:int) pow f`;
    `x' * u:int`; `y' * u:int`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; INT_PRIME];
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(u':int) pow 2 * ((&p:int) pow f) pow 2 * A + u pow 2 * B` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[INT_POW_ADD] THEN
    SPEC_TAC(`(&p:int) pow K`,`pk:int`) THEN
    SPEC_TAC(`(&p:int) pow e`,`pe:int`) THEN
    SPEC_TAC(`(&p:int) pow f`,`pf:int`) THEN
    CONV_TAC INT_RING]);;

let SZL_SWAP = prove
 (`!p K a:int b:int c:int d:int.
        (?X Y Z W. ~(&p divides X /\ &p divides Y /\ &p divides Z /\
                     &p divides W) /\
                   &p pow K divides
                   (c * X pow 2 + d * Y pow 2 + a * Z pow 2 + b * W pow 2))
        ==> ?X Y Z W. ~(&p divides X /\ &p divides Y /\ &p divides Z /\
                        &p divides W) /\
                      &p pow K divides
                      (a * X pow 2 + b * Y pow 2 + c * Z pow 2 +
                       d * W pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Z:int`; `W:int`; `X:int`; `Y:int`] THEN
  ASM_SMT_TAC[]);;

let SZL_PAD = prove
 (`!p K a:int b:int c:int d:int s:int x:int y:int z:int.
        z = &0 /\ ~(&p divides x /\ &p divides y) /\
        &p pow K divides (a * x pow 2 + b * y pow 2 + s * z pow 2)
        ==> ?X Y Z W. ~(&p divides X /\ &p divides Y /\ &p divides Z /\
                        &p divides W) /\
                      &p pow K divides
                      (a * X pow 2 + b * Y pow 2 + c * Z pow 2 +
                       d * W pow 2)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `&0:int`; `&0:int`] THEN
  ASM_SMT_TAC[]);;

let SZL_COMBINE_AT = prove
 (`!p K a:int b:int c:int d:int t:int x:int y:int z:int
    x':int y':int z':int.
        prime p /\ ~(&p pow 2 divides t) /\ 2 <= K /\
        ~(&p divides x /\ &p divides y /\ &p divides z) /\
        &p pow K divides (a * x pow 2 + b * y pow 2 + --t * z pow 2) /\
        ~(&p divides x' /\ &p divides y' /\ &p divides z') /\
        &p pow K divides (c * x' pow 2 + d * y' pow 2 + t * z' pow 2)
        ==> ?X Y Z W. ~(&p divides X /\ &p divides Y /\ &p divides Z /\
                        &p divides W) /\
                      &p pow K divides
                      (a * X pow 2 + b * Y pow 2 + c * Z pow 2 +
                       d * W pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&p divides (x:int) /\ &p divides (y:int))` ASSUME_TAC THENL
   [ASM_SMT_TAC[SZL_BINARY_PRIM; INT_DIVIDES_RNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides (x':int) /\ &p divides (y':int))` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[SZL_BINARY_PRIM];
    ALL_TAC] THEN
  ASM_CASES_TAC `z:int = &0` THENL
   [ASM_SIMP_TAC[SZL_PAD];
    ALL_TAC] THEN
  ASM_CASES_TAC `z':int = &0` THENL
   [MATCH_MP_TAC SZL_SWAP THEN ASM_SIMP_TAC[SZL_PAD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `z:int`] INT_PPOW_EXTRACT) THEN
  MP_TAC(SPECL [`p:num`; `z':int`] INT_PPOW_EXTRACT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e':num`; `u':int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `u:int`] THEN STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL [`e:num`; `e':num`] LE_CASES) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `f:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS]) THENL
   [ASM_SMT_TAC[SZL_CORE];
    MATCH_MP_TAC SZL_SWAP THEN
    ASM_SMT_TAC[SZL_CORE]]);;

let SZL_COMBINE_SQFREE = prove
 (`!p a:int b:int c:int d:int t:int.
        prime p /\ ~(&p pow 2 divides t) /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (a * x pow 2 + b * y pow 2 + --t * z pow 2)) /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (c * x pow 2 + d * y pow 2 + t * z pow 2))
        ==> !k. ?x y z w. ~(&p divides x /\ &p divides y /\
                            &p divides z /\ &p divides w) /\
                          &p pow k divides
                          (a * x pow 2 + b * y pow 2 + c * z pow 2 +
                           d * w pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ab") (LABEL_TAC "cd")))) THEN
  X_GEN_TAC `k:num` THEN
  REMOVE_THEN "ab" (X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC)) o SPEC `(k:num) + 2`) THEN
  REMOVE_THEN "cd" (X_CHOOSE_THEN `x':int` (X_CHOOSE_THEN `y':int`
    (X_CHOOSE_THEN `z':int` STRIP_ASSUME_TAC)) o SPEC `(k:num) + 2`) THEN
  MP_TAC(SPECL
   [`p:num`; `(k:num) + 2`; `a:int`; `b:int`; `c:int`; `d:int`; `t:int`;
    `x:int`; `y:int`; `z:int`; `x':int`; `y':int`; `z':int`]
   SZL_COMBINE_AT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `2 <= (k:num) + 2`; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `Y:int`; `Z:int`; `W:int`] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC INT_DIVIDES_TRANS `(&p:int) pow ((k:num) + 2)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC);;

let QUATERNARY_LOCAL_COMBINE = prove
 (`!p a b c d t.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(c = &0) /\ ~(d = &0) /\
        ~(t = &0) /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (a * x pow 2 + b * y pow 2 + --t * z pow 2)) /\
        (!k. ?x y z. ~(&p divides x /\ &p divides y /\ &p divides z) /\
                     &p pow k divides
                     (c * x pow 2 + d * y pow 2 + t * z pow 2))
        ==> !k. ?x y z w. ~(&p divides x /\ &p divides y /\
                            &p divides z /\ &p divides w) /\
                          &p pow k divides
                          (a * x pow 2 + b * y pow 2 + c * z pow 2 +
                           d * w pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SZL_SQ_PART) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC SZL_COMBINE_SQFREE THEN EXISTS_TAC `t0:int` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SZL_TERNARY_SCALE THENL
   [EXISTS_TAC `--(((&p:int) pow m) pow 2 * t0)`;
    EXISTS_TAC `((&p:int) pow m) pow 2 * t0`] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert symbol identities for the form <a, b, -ab, -c>, c nonzero: the    *)
(* ternary conditions for <a, b, -t> and <-ab, -c, t> are (at,bt) = 1 and    *)
(* (abt,ct) = 1, and (at,bt) = (a,b)(t,-ab) (SZL_HILBERT_MUL_T). If -abc is  *)
(* a p-adic square then (ab,c) = 1 (SZL_HILBERT_SQUARE_ONE).                 *)
(* ------------------------------------------------------------------------- *)

let SZL_HILBERT_SPLIT_AB = prove
 (`!p a:int b:int.
        prime p /\ ~(a = &0) /\ ~(b = &0)
        ==> hilbert_symbol p (--(a * --(a * b))) (--(b * --(a * b))) =
            hilbert_symbol p a b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(a * --(a * b)) = a pow 2 * b:int` SUBST1_TAC THENL
   [CONV_TAC INT_RING; ALL_TAC] THEN
  SUBGOAL_THEN `--(b * --(a * b)) = b pow 2 * a:int` SUBST1_TAC THENL
   [CONV_TAC INT_RING; ALL_TAC] THEN
  ASM_SMT_TAC[HILBERT_SYMBOL_MUL_SQUARE; HILBERT_SYMBOL_SYM]);;

let SZL_HILBERT_MUL_T = prove
 (`!p a:int b:int t:int.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(t = &0)
        ==> hilbert_symbol p (a * t) (b * t) =
            hilbert_symbol p a b * hilbert_symbol p t (--(a * b))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `hilbert_symbol p a b *
    hilbert_symbol p t (--(a * b)) * hilbert_symbol p t (--t)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[HILBERT_SYMBOL_NEG_SELF; INT_MUL_RID]] THEN
  MP_TAC(ISPECL [`p:num`; `t:int`; `--(a * b):int`; `--t:int`]
    HILBERT_SYMBOL_MUL) THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_ENTIRE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; HILBERT_SYMBOL_MUL;
    SZH_HILBERT_LMUL; INT_ENTIRE] THEN
  SUBST1_TAC(ISPECL [`p:num`; `a:int`; `t:int`] HILBERT_SYMBOL_SYM) THEN
  CONV_TAC INT_RING);;

let SZL_HILBERT_SQUARE_ONE = prove
 (`!p a:int c:int.
        prime p /\ ~(a = &0) /\ ~(c = &0) /\ padic_square p (--(a * c))
        ==> hilbert_symbol p a c = &1`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `hilbert_symbol p a c * hilbert_symbol p a (--(a * c))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[HILBERT_SYMBOL_SYM; PADIC_SQUARE_HILBERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `a:int`; `c:int`; `--(a * c):int`]
    HILBERT_SYMBOL_MUL) THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_ENTIRE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `c * --(a * c):int = c pow 2 * --a` SUBST1_TAC THENL
   [CONV_TAC INT_RING; ALL_TAC] THEN
  ASM_SMT_TAC[HILBERT_SYMBOL_SYM; HILBERT_SYMBOL_MUL_SQUARE;
    HILBERT_SYMBOL_NEG_SELF]);;

(* ------------------------------------------------------------------------- *)
(* An isotropic ternary form over Q is universal.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* If Q(X,Y,Z) = 0 and the bilinear form B((X,Y,Z),(u,v,w)) is nonzero,     *)
(* then Q(l X + u, l Y + v, l Z + w) = 2 l B + Q(u,v,w) takes any value c.   *)
(* ------------------------------------------------------------------------- *)

let SZR_UNIVERSAL_DIR = prove
 (`!A B C X Y Z u v w c.
        rational A /\ rational B /\ rational C /\
        rational X /\ rational Y /\ rational Z /\
        rational u /\ rational v /\ rational w /\ rational c /\
        ~(A * X * u + B * Y * v + C * Z * w = &0) /\
        A * X pow 2 + B * Y pow 2 + C * Z pow 2 = &0
        ==> ?x y z. rational x /\ rational y /\ rational z /\
                    A * x pow 2 + B * y pow 2 + C * z pow 2 = c`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(c - (A * u pow 2 + B * v pow 2 + C * w pow 2)) /
     (&2 * (A * X * u + B * Y * v + C * Z * w)) * X + u`;
    `(c - (A * u pow 2 + B * v pow 2 + C * w pow 2)) /
     (&2 * (A * X * u + B * Y * v + C * Z * w)) * Y + v`;
    `(c - (A * u pow 2 + B * v pow 2 + C * w pow 2)) /
     (&2 * (A * X * u + B * Y * v + C * Z * w)) * Z + w`] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RATIONAL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `A * X pow 2 + B * Y pow 2 + C * Z pow 2 = &0:real` THEN
  UNDISCH_TAC `~(A * X * u + B * Y * v + C * Z * w = &0:real)` THEN
  CONV_TAC REAL_FIELD);;

let TERNARY_ISOTROPIC_UNIVERSAL = prove
 (`!A B C X Y Z c.
        rational A /\ rational B /\ rational C /\
        rational X /\ rational Y /\ rational Z /\ rational c /\
        ~(A = &0) /\ ~(B = &0) /\ ~(C = &0) /\
        ~(X = &0 /\ Y = &0 /\ Z = &0) /\
        A * X pow 2 + B * Y pow 2 + C * Z pow 2 = &0
        ==> ?x y z. rational x /\ rational y /\ rational z /\
                    A * x pow 2 + B * y pow 2 + C * z pow 2 = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SZR_UNIVERSAL_DIR THEN
  MAP_EVERY EXISTS_TAC [`X:real`; `Y:real`; `Z:real`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(X:real = &0) \/ ~(Y:real = &0) \/ ~(Z:real = &0)`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1:real`; `&0:real`; `&0:real`];
    MAP_EVERY EXISTS_TAC [`&0:real`; `&1:real`; `&0:real`];
    MAP_EVERY EXISTS_TAC [`&0:real`; `&0:real`; `&1:real`]] THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; REAL_MUL_RZERO; REAL_MUL_RID;
                  REAL_ADD_LID; REAL_ADD_RID; REAL_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* Traces are p-integral where the quaternion algebra ramifies.              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol identity (at, bt) = (a, b) (abt, t).                   *)
(* ------------------------------------------------------------------------- *)

let SZI_HILBERT_IDENTITY = prove
 (`!p a b t:int.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(t = &0)
        ==> hilbert_symbol p (a * t) (b * t) =
            hilbert_symbol p a b * hilbert_symbol p ((a * b) * t) t`,
  ASM_SMT_TAC[SZH_HILBERT_LMUL; INT_ENTIRE;
    HILBERT_SYMBOL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The two halves of the split, in the form TERNARY_LOCAL_HILBERT gives.     *)
(* ------------------------------------------------------------------------- *)

let SZI_HILBERT_SPLIT = prove
 (`!p a b m t:int.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\ ~(m = &0) /\ ~(t = &0) /\
        hilbert_symbol p (--(a * --t)) (--(b * --t)) = &1 /\
        hilbert_symbol p (--(--(a * b) * t)) (--(--(m pow 2) * t)) = &1
        ==> hilbert_symbol p a b = &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_MUL_RNEG; INT_MUL_LNEG; INT_NEG_NEG] THEN
  ASM_SMT_TAC[HILBERT_SYMBOL_SYM; HILBERT_SYMBOL_MUL_SQUARE;
    SZI_HILBERT_IDENTITY]);;

(* ------------------------------------------------------------------------- *)
(* Traces of norm-1 quaternions are p-integral at a ramified prime p.        *)
(* ------------------------------------------------------------------------- *)

let QUATERNION_TRACE_INTEGRAL = prove
 (`!p a b x1 x2 x3 x4.
        prime p /\ ~(a = &0) /\ ~(b = &0) /\
        hilbert_symbol p a b = --(&1) /\
        rational x1 /\ rational x2 /\ rational x3 /\ rational x4 /\
        x1 pow 2 - real_of_int a * x2 pow 2 - real_of_int b * x3 pow 2 +
        real_of_int a * real_of_int b * x4 pow 2 = &1
        ==> rat_pint p (&2 * x1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `&2 * x1` RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(n:int = &0)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_LOWEST] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&p divides (m:int))` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_COPRIME; INT_DIVIDES_ONE; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&p divides ((m:int) pow 2 - &4 * n pow 2))` ASSUME_TAC
  THENL
   [ASM_MESON_TAC[PRIME_INT_DIVPROD_EQ; INTEGER_RULE
     `(q:int) divides n /\ q divides (m pow 2 - &4 * n pow 2)
      ==> q divides m * m`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qform_isotropic 4
     (\i. if i = 1 then a else if i = 2 then b else if i = 3 then --(a * b)
          else --((m:int) pow 2 - &4 * n pow 2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[QFORM_ISOTROPIC_4; ARITH_EQ] THEN
    MAP_EVERY UNDISCH_TAC [`rational x4`; `rational x3`; `rational x2`] THEN
    REWRITE_TAC[RATIONAL_INT_FRAC; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`r2:int`; `s2:int`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`r3:int`; `s3:int`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`r4:int`; `s4:int`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`&2 * n * r2 * s3 * s4:int`; `&2 * n * s2 * r3 * s4:int`;
      `&2 * n * s2 * s3 * r4:int`; `s2 * s3 * s4:int`] THEN
    ASM_REWRITE_TAC[INT_ENTIRE; int_eq; int_add_th; int_mul_th; int_pow_th;
      int_neg_th; int_sub_th; int_of_num_th] THEN
    SUBGOAL_THEN `~(real_of_int n = &0) /\ ~(real_of_int s2 = &0) /\
                  ~(real_of_int s3 = &0) /\ ~(real_of_int s4 = &0)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`x4 = real_of_int r4 / real_of_int s4`;
      `x3 = real_of_int r3 / real_of_int s3`;
      `x2 = real_of_int r2 / real_of_int s2`;
      `&2 * x1 = real_of_int m / real_of_int n`;
      `x1 pow 2 - real_of_int a * x2 pow 2 - real_of_int b * x3 pow 2 +
       real_of_int a * real_of_int b * x4 pow 2 = &1`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((m:int) pow 2 - &4 * n pow 2 = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `4`;
    `\i. if i = 1 then a else if i = 2 then b else if i = 3 then --(a * b)
         else --((m:int) pow 2 - &4 * n pow 2)`;
    `4`; `--((m:int) pow 2)`; `0`]
   QFORM_LOCAL_SQUARE_CLASS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH; INT_POW; INT_DIVIDES_1; ADD_CLAUSES; INT_POW_1;
                    INT_DIVIDES_RNEG; INT_NEG_EQ_0;
                      QFORM_ISOTROPIC_IMP_LOCAL] THEN
    REWRITE_TAC[int_congruent] THEN
    UNDISCH_TAC `(&p:int) divides n` THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `--(&2 * (k:int) pow 2)` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      EXISTS_TAC `--(&4 * &p * (k:int) pow 2)` THEN CONV_TAC INT_RING];
    REWRITE_TAC[QFORM_LOCAL_ISOTROPIC_4; ARITH_EQ] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `--(a * b):int`;
                `--((m:int) pow 2)`] QUATERNARY_LOCAL_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_ENTIRE; INT_POW_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `t:int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `--t:int`]
    TERNARY_LOCAL_HILBERT) THEN
  MP_TAC(SPECL [`p:num`; `--(a * b):int`; `--((m:int) pow 2)`; `t:int`]
    TERNARY_LOCAL_HILBERT) THEN
  ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0; SZI_HILBERT_SPLIT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_poonenq_iface;;
type_invention_error := ellport_poonenq_tie;;

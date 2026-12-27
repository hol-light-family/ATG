(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the local scan of the initial       *)
(* lattice at 4, 5 and 9, and the local goal.                                *)
(*                                                                           *)
(* The file has two parts: the checker, as a proposition (the definitions    *)
(* beal_klein_initial_index ... beal_klein_initial_check), and the way from  *)
(* the checker to the local goal (beal_klein_initial_reps, _valid, _scanned, *)
(* _label, _a1, _b1 and the theorems BEAL_KLEIN_INITIAL_PRIMITIVE_NOT_ZERO   *)
(* ... BEAL_KLEIN_INITIAL_LOCAL_GOAL).                                       *)
(*                                                                           *)
(* Main results:                                                             *)
(*   BEAL_KLEIN_INITIAL_LOCAL_CHECK4, _CHECK5, _CHECK9                       *)
(*       a computation, proved by inference in the three files               *)
(*       Beal/beal_klein_initial_local_lemmas.ml,                            *)
(*       Beal/beal_klein_initial_local_tools.ml and                          *)
(*       Beal/beal_klein_initial_local_run.ml, which are loaded after the    *)
(*       definitions of the checker below and use them                       *)
(*   BEAL_KLEIN_INITIAL_LOCAL_GOAL                                           *)
(*       the local goal (no constant names it: it is the statement): for a   *)
(*       solution there are Bezout coefficients for which the initial tensor *)
(*       is legal (the three checks are cited in its proof)                  *)
(*                                                                           *)
(* The method. For a configuration (n,p,k,...) = (4,2,4), (5,5,5), (9,3,3)   *)
(* and each label (h,t,j) modulo n that can be the reduction of (z,v,u^2)    *)
(* for a solution (relevant), compute the initial tensor modulo n, with the  *)
(* Bezout coefficients a0 = (h^3)^11 and b0 = (1 - a0 h^3) j^11 (valid       *)
(* modulo n: error = 0), and verify at all vectors of 3-space modulo n:      *)
(* divisibility of g3 by 3, the mask at vectors that are not zero modulo p,  *)
(* and, for pairs of vectors that carry flagged exceptions, dependence       *)
(* modulo p. k is the modulus for t (a division by 3 is lost at 9).          *)
(*                                                                           *)
(* The computation (exhaustive over residues; no certificate, the data are   *)
(* the three masks). BEAL_KLEIN_INITIAL_LOCAL_CHECK4, _CHECK5, _CHECK9 state *)
(* beal_klein_initial_check for the three configurations. Sizes: labels      *)
(* 64 + 125 + 729, of which 6 + 14 + 33 = 53 are relevant; vector            *)
(* evaluations 384 + 1,750 + 24,057 = 26,191 (each: q, h, g3 and that of     *)
(* the tensor at a vector, about 384 multiplications, with values below 81   *)
(* when reduced modulo n); pairs of flagged vectors 0 + 128 + 31,104 (a      *)
(* cross product modulo p each). The proof by inference reduces modulo n     *)
(* along the way (BEAL_KLEIN_ISMAP_MODEQ_... of Beal/beal_klein_map.ml).     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The checker is a proposition over the integers: the formulas (the int   *)
(*   versions of Beal/beal_klein_definitions.ml) at vectors and labels with  *)
(*   entries in [0,n), exact, and every test is a divisibility or a residue. *)
(*   All tested quantities depend only on residues modulo n.                 *)
(* - The exception data left and right of a configuration are lists of       *)
(*   quadruples: beal_klein_initial_flagged n k xs i says that some member   *)
(*   of xs has index i. A configuration is (n,p,k,mask,left,right).          *)
(* - beal_klein_initial_third a is a div &3 + (a rem &3) * &7 on int (div    *)
(*   and rem are Euclidean); 3 * third a = a + 20 (a rem 3), which is a      *)
(*   modulo 4 and 5 always and modulo 9 iff 3 divides a.                     *)
(* - Equalities of residues modulo n are congruences modulo &n (entrywise:   *)
(*   beal_klein_ivec_modeq, beal_klein_iform_modeq); the representatives     *)
(*   beal_klein_initial_reps n v are the remainders.                         *)
(*   beal_klein_initial_scanned C A is: C is valid and some integer form B   *)
(*   congruent to A modulo n passes the scan.                                *)
(* - The conjunction of the checks of the three configurations has no        *)
(*   constant and no theorem of its own: the three conjuncts are the         *)
(*   theorems BEAL_KLEIN_INITIAL_LOCAL_CHECK4, _CHECK5, _CHECK9, and the     *)
(*   proof of BEAL_KLEIN_INITIAL_LOCAL_GOAL cites them.                      *)
(* - A solution is u v z (beal_klein_solution u v z); its label is           *)
(*   (z,v,u^2) (beal_klein_initial_label u v z).                             *)
(*                                                                           *)
(* Lemmas: BEAL_KLEIN_INITIAL_LOCAL_DIVISIBLE_MODEQ, _FLAGGED_ROW,           *)
(* _DIVIDES_REM, _CONG_NEG and the tactic BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC  *)
(* here; BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL, _IVEC_MODEQ_SYM,          *)
(* _IVEC_MODEQ_TRANS and _RESIDUE_CONG in                                    *)
(* Beal/beal_klein_initial_local_lemmas.ml. The computation takes about 6    *)
(* seconds (its account is in Beal/beal_klein_initial_local_run.ml and       *)
(* Beal/beal_klein_initial_local_tools.ml).                                  *)
(* Inputs: Beal/beal_klein_lattice_conditions.ml, Beal/beal_klein_map.ml     *)
(* (congruences), Beal/beal_klein_linear.ml.                                 *)
(* Priority: int.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice_conditions.ml";;

prioritize_num();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The checker, as a proposition.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_klein_initial_index = new_definition
 `beal_klein_initial_index (n:num) (k:num) (q:int) (h:int) (t:int) =
        (beal_klein_residue n q * n + beal_klein_residue n h) * k +
          beal_klein_residue k t`;;

(* Some member of the list has index i.                                      *)

let beal_klein_initial_flagged = new_definition
 `beal_klein_initial_flagged (n:num) (k:num) (xs:(beal_klein_iinvdata)list)
   (i:num) <=>
        ?q h t j. MEM (q,h,t,j) xs /\ beal_klein_initial_index n k q h t = i`;;

(* The configurations (n,p,k,mask,left,right). k is the modulus for the      *)
(* values of t, allowing for a division by 3. left, right are the exception  *)
(* data to be shown incompatible (for a pair independent modulo p): at 5 one *)
(* rules out q = 3 given another exception; at 9, a pair both with q <> 3;   *)
(* at 4 this test is skipped.                                                *)

let beal_klein_initial_c4 = new_definition
 `beal_klein_initial_c4 = (4,2,4,beal_klein_mask4,
           []:(beal_klein_iinvdata)list,
           []:(beal_klein_iinvdata)list)`;;

let beal_klein_initial_c5 = new_definition
 `beal_klein_initial_c5 = (5,5,5,beal_klein_mask5,
           FILTER (\(q,h,t,j). q = &3) beal_klein_exceptions,
           beal_klein_exceptions)`;;

let beal_klein_initial_c9 = new_definition
 `beal_klein_initial_c9 = (9,3,3,beal_klein_mask9,
           FILTER (\(q,h,t,j). ~(q = &3)) beal_klein_exceptions,
           FILTER (\(q,h,t,j). ~(q = &3)) beal_klein_exceptions)`;;

(* Vectors with entries in [0,n), and vectors divisible by p.                *)

let beal_klein_initial_inbox = new_definition
 `beal_klein_initial_inbox (n:num) ((x,y,z):beal_klein_ivec) <=>
        &0 <= x /\ x < &n /\ &0 <= y /\ y < &n /\ &0 <= z /\ z < &n`;;

let beal_klein_initial_divisible = new_definition
 `beal_klein_initial_divisible (p:num) ((x,y,z):beal_klein_ivec) <=>
        &p divides x /\ &p divides y /\ &p divides z`;;

(* A label has three components (h,t,j).                                     *)

let beal_klein_initial_start = new_definition
 `beal_klein_initial_start ((h,t,j):beal_klein_ivec) =
   (&0,h,t,j):beal_klein_iinvdata`;;

(* The first local Bezout coefficient (for h^3) and the second (for j).      *)

let beal_klein_initial_a0 = new_definition
 `beal_klein_initial_a0 ((h,t,j):beal_klein_ivec) = (h pow 3) pow 11`;;

let beal_klein_initial_b0 = new_definition
 `beal_klein_initial_b0 ((h,t,j):beal_klein_ivec) = (&1 -
   beal_klein_initial_a0 (h,t,j) * h pow 3) * j pow 11`;;

let beal_klein_initial_error = new_definition
 `beal_klein_initial_error ((h,t,j):beal_klein_ivec) =
        &1 - (beal_klein_initial_a0 (h,t,j) * h pow 3 + beal_klein_initial_b0
          (h,t,j) * j)`;;

let beal_klein_initial_tensor = new_definition
 `beal_klein_initial_tensor (n:num) (d:beal_klein_ivec) =
        beal_klein_iinvdata_mainform (beal_klein_initial_start d)
          (beal_klein_initial_a0 d rem &n) (beal_klein_initial_b0 d rem &n)`;;

(* Try to divide by 3 (note that 3 * 7 = 1 modulo 4 and 5).                  *)

let beal_klein_initial_third = new_definition
 `beal_klein_initial_third (a:int) = a div &3 + (a rem &3) * &7`;;

let beal_klein_initial_ghat = new_definition
 `beal_klein_initial_ghat (B:beal_klein_iform) (v:beal_klein_ivec) =
        (beal_klein_initial_third (FST(beal_klein_iform_g3 B v)),
         beal_klein_initial_third (FST(SND(beal_klein_iform_g3 B v))),
         beal_klein_initial_third (SND(SND(beal_klein_iform_g3 B v))))`;;

let beal_klein_initial_that = new_definition
 `beal_klein_initial_that (B:beal_klein_iform) (v:beal_klein_ivec) =
        beal_klein_ivec_dot (beal_klein_initial_ghat B v)
         (beal_klein_imat_mulvec (beal_klein_imat_adj (beal_klein_iform_bigm B
           v)) (beal_klein_initial_ghat B v))`;;

(* The modular conditions of a solution.                                     *)

let beal_klein_initial_relevant = new_definition
 `beal_klein_initial_relevant
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        ((h,t,j):beal_klein_ivec) <=>
        &n divides (j pow 2 + t pow 3 - h pow 7) /\
        ~(&p divides j /\ &p divides t) /\
        ?u:num. u < n /\ &n divides (j - &u pow 2)`;;

(* The index into the masks.                                                 *)

let beal_klein_initial_idx = new_definition
 `beal_klein_initial_idx
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        (B:beal_klein_iform) (v:beal_klein_ivec) =
        beal_klein_initial_index n k (beal_klein_iform_q B v)
          (beal_klein_iform_h B v) (beal_klein_initial_that B v)`;;

(* All vectors are ok (the division by 3 and the mask at vectors that are    *)
(* not zero modulo p) and all pairs flagged left and right are dependent     *)
(* modulo p.                                                                 *)

let beal_klein_initial_scan = new_definition
 `beal_klein_initial_scan
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        (B:beal_klein_iform) <=>
        (!v. beal_klein_initial_inbox n v
             ==> beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B v)
               (beal_klein_ivec_scale (&3) (beal_klein_initial_ghat B v)) /\
                 (beal_klein_initial_divisible p v \/
                  ODD(mask DIV
                      2 EXP (beal_klein_initial_idx (n,p,k,mask,left,right) B
                        v)))) /\
        (!v w. beal_klein_initial_inbox n v /\ beal_klein_initial_inbox n w /\
               beal_klein_initial_flagged n k left (beal_klein_initial_idx
                 (n,p,k,mask,left,right) B v) /\
               beal_klein_initial_flagged n k right (beal_klein_initial_idx
                 (n,p,k,mask,left,right) B w)
               ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v
                 w))`;;

let beal_klein_initial_check = new_definition
 `beal_klein_initial_check
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
           <=>
        !d. beal_klein_initial_inbox n d /\ beal_klein_initial_relevant
          (n,p,k,mask,left,right) d
            ==> &n divides beal_klein_initial_error d /\
                beal_klein_initial_scan (n,p,k,mask,left,right)
                  (beal_klein_initial_tensor n d)`;;

(* The computation. The three checks are proved by inference in the files    *)
(* loaded here, which use the definitions above (so this line cannot be      *)
(* moved to the head of the file): BEAL_KLEIN_INITIAL_LOCAL_CHECK4,          *)
(* _CHECK5, _CHECK9.                                                         *)

needs "Beal/beal_klein_initial_local_run.ml";;

(* ------------------------------------------------------------------------- *)
(* From the checker to the local goal.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_INITIAL_PRIMITIVE_NOT_ZERO = prove
 (`!v (m:num). beal_klein_initial_primitive v /\ 1 < m ==>
   ~(beal_klein_initial_divisible m v)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_initial_primitive; EXISTS_PAIR_THM;
              beal_klein_initial_divisible; beal_klein_ivec_dot] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&m:int) divides &1` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INT_DIVIDES_ADD; INT_DIVIDES_RMUL];
    REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ] THEN
    ASM_ARITH_TAC]);;

(* The representatives in [0,n).                                             *)

let beal_klein_initial_reps = new_definition
 `beal_klein_initial_reps (n:num) ((x,y,z):beal_klein_ivec) = (x rem &n,y rem
   &n,z rem &n)`;;

let BEAL_KLEIN_INITIAL_REPS_MEM = prove
 (`!n v. 0 < n ==> beal_klein_initial_inbox n (beal_klein_initial_reps n v)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_initial_reps;
              beal_klein_initial_inbox] THEN
  ASM_SMT_TAC[]);;

let BEAL_KLEIN_INITIAL_REPS_MAP = prove
 (`!n v. beal_klein_ivec_modeq (&n) (beal_klein_initial_reps n v) v`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_initial_reps;
              beal_klein_ivec_modeq; INT_CONG_LREM; INT_CONG_REFL]);;

let beal_klein_initial_valid = new_definition
 `beal_klein_initial_valid
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
           <=>
        0 < n /\ 1 < p /\ p divides n /\ 0 < k /\
        !x:int. &n divides &3 * x ==> &k divides x`;;

(* The three configurations are valid.                                       *)

let BEAL_KLEIN_INITIAL_VALID_CONFIGS = prove
 (`beal_klein_initial_valid beal_klein_initial_c4 /\ beal_klein_initial_valid
   beal_klein_initial_c5 /\ beal_klein_initial_valid beal_klein_initial_c9`,
  REWRITE_TAC[beal_klein_initial_c4; beal_klein_initial_c5;
              beal_klein_initial_c9; beal_klein_initial_valid; ARITH;
              DIVIDES_REFL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `2` THEN ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    MESON_TAC[INT_ARITH `&3 * x:int = &4 * y ==> x = &4 * (x - y)`];
    REWRITE_TAC[int_divides] THEN
    MESON_TAC[INT_ARITH `&3 * x:int = &5 * y ==> x = &5 * (&2 * y - x)`];
    REWRITE_TAC[divides] THEN EXISTS_TAC `3` THEN ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    MESON_TAC[INT_ARITH `&3 * x:int = &9 * y ==> x = &3 * y`]]);;

(* Divisibility of a vector by p depends only on the vector modulo n when    *)
(* p divides n. (That entrywise congruence of vectors is an equivalence,     *)
(* BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL, _IVEC_MODEQ_SYM,                *)
(* _IVEC_MODEQ_TRANS, and BEAL_KLEIN_INITIAL_LOCAL_RESIDUE_CONG are in       *)
(* Beal/beal_klein_initial_local_lemmas.ml.)                                 *)

let BEAL_KLEIN_INITIAL_LOCAL_DIVISIBLE_MODEQ = prove
 (`!n p u v. p divides n /\ beal_klein_ivec_modeq (&n) u v /\
             beal_klein_initial_divisible p u
             ==> beal_klein_initial_divisible p v`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_ivec_modeq;
              beal_klein_initial_divisible; num_divides] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_VALID_THIRD_RES = prove
 (`!n p k mask left right (a:int) (x:int).
        beal_klein_initial_valid (n,p,k,mask,left,right) /\
        (&3 * a == &3 * x) (mod &n)
        ==> beal_klein_residue k a = beal_klein_residue k x`,
  REWRITE_TAC[beal_klein_initial_valid; beal_klein_residue] THEN
  ASM_SMT_TAC[INT_REM_EQ; INT_CONG; INT_SUB_LDISTRIB]);;

let beal_klein_initial_scanned = new_definition
 `beal_klein_initial_scanned
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        (A:beal_klein_iform) <=>
        beal_klein_initial_valid (n,p,k,mask,left,right) /\
        ?B. beal_klein_iform_modeq (&n) B A /\ beal_klein_initial_scan
          (n,p,k,mask,left,right) B`;;

(* The scan at each vector (B: the form in beal_klein_initial_scanned).      *)

let BEAL_KLEIN_INITIAL_SCANNED_EACH = prove
 (`!n p k mask left right A B v.
        beal_klein_initial_valid (n,p,k,mask,left,right) /\
          beal_klein_iform_modeq (&n) B A /\
        beal_klein_initial_scan (n,p,k,mask,left,right) B
        ==> beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 A v)
                      (beal_klein_ivec_scale (&3) (beal_klein_initial_ghat B
                        (beal_klein_initial_reps n v))) /\
            (beal_klein_initial_primitive v
             ==> ODD(mask DIV
                     2 EXP (beal_klein_initial_idx (n,p,k,mask,left,right) B
                                   (beal_klein_initial_reps n v))))`,
  ASM_SMT_TAC[beal_klein_initial_scan; beal_klein_initial_valid;
    BEAL_KLEIN_INITIAL_REPS_MEM; BEAL_KLEIN_ISMAP_MODEQ_G3;
    BEAL_KLEIN_INITIAL_REPS_MAP; BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_SYM;
    BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_TRANS;
    BEAL_KLEIN_INITIAL_PRIMITIVE_NOT_ZERO;
    BEAL_KLEIN_INITIAL_LOCAL_DIVISIBLE_MODEQ]);;

let BEAL_KLEIN_INITIAL_SCANNED_INTEGRAL = prove
 (`!n p k mask left right A.
        beal_klein_initial_scanned (n,p,k,mask,left,right) A /\ 3 divides n
        ==> beal_klein_initial_integral A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_initial_scanned] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `B:beal_klein_iform`
      STRIP_ASSUME_TAC)) MP_TAC) THEN
  REWRITE_TAC[num_divides] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_klein_initial_integral; beal_klein_initial_g] THEN
  X_GEN_TAC `v:beal_klein_ivec` THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_INITIAL_SCANNED_EACH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`beal_klein_initial_ghat B (beal_klein_initial_reps n v)`,
           `e:beal_klein_ivec`) THEN
  SPEC_TAC(`beal_klein_iform_g3 A v`,`w:beal_klein_ivec`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_ivec_modeq;
              beal_klein_ivec_scale; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `x:int = &3 * y <=> &3 * y = x`;
              INT_MUL_DIV_EQ] THEN
  REPEAT CONJ_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC th THEN UNDISCH_TAC `(&3:int) divides &n` THEN
    SPEC_TAC(`&3:int`,`d:int`) THEN CONV_TAC INTEGER_RULE));;

(* If 3 x = 3 y then three times a bilinear form at (x,x) and at (y,y)       *)
(* agree. So computing t with an approximate g modulo n loses only one       *)
(* factor 3.                                                                 *)

let BEAL_KLEIN_INITIAL_THREE_BILINEAR = prove
 (`!(n:int) M x y.
        beal_klein_ivec_modeq n (beal_klein_ivec_scale (&3) x)
          (beal_klein_ivec_scale (&3) y)
        ==> (&3 * beal_klein_ivec_dot x (beal_klein_imat_mulvec M x) ==
             &3 * beal_klein_ivec_dot y (beal_klein_imat_mulvec M y)) (mod n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(beal_klein_ivec_modeq ::
              BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_SCANNED_IDX_EQ = prove
 (`!n p k mask left right A B v.
        beal_klein_initial_valid (n,p,k,mask,left,right) /\
          beal_klein_iform_modeq (&n) B A /\
        beal_klein_initial_scan (n,p,k,mask,left,right) B /\
          beal_klein_initial_integral A
        ==> beal_klein_initial_idx (n,p,k,mask,left,right) B
          (beal_klein_initial_reps n v) =
            beal_klein_initial_index n k (beal_klein_iform_q A v)
              (beal_klein_iform_h A v) (beal_klein_initial_t A v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_klein_initial_idx; beal_klein_initial_index] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_INITIAL_SCANNED_EACH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `r = beal_klein_initial_reps n v` THEN
  SUBGOAL_THEN `beal_klein_ivec_modeq (&n) r v` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[BEAL_KLEIN_INITIAL_REPS_MAP];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_INITIAL_LOCAL_RESIDUE_CONG;
     BEAL_KLEIN_ISMAP_MODEQ_Q; BEAL_KLEIN_ISMAP_MODEQ_H];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_INITIAL_VALID_THIRD_RES THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `p:num`; `mask:num`; `left:(beal_klein_iinvdata)list`;
    `right:(beal_klein_iinvdata)list`] THEN
  ASM_REWRITE_TAC[beal_klein_initial_that; beal_klein_initial_t] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC
   `&3 * beal_klein_ivec_dot (beal_klein_initial_g A v)
          (beal_klein_imat_mulvec
             (beal_klein_imat_adj (beal_klein_iform_bigm B r))
             (beal_klein_initial_g A v))` THEN
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_THREE_BILINEAR;
    BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_SYM; beal_klein_initial_integral;
    INT_CONG_LMUL; BEAL_KLEIN_ISMAP_MODEQ_DOT;
    BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL; BEAL_KLEIN_ISMAP_MODEQ_MULVEC;
    BEAL_KLEIN_ISMAP_MODEQ_ADJ; BEAL_KLEIN_ISMAP_MODEQ_BIGM]);;

let BEAL_KLEIN_INITIAL_SCANNED_OK = prove
 (`!n p k mask left right A v.
        beal_klein_initial_scanned (n,p,k,mask,left,right) A /\
          beal_klein_initial_integral A /\
        beal_klein_initial_primitive v
        ==> beal_klein_mask_test n k mask (beal_klein_iform_q A v)
          (beal_klein_iform_h A v) (beal_klein_initial_t A v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_initial_scanned] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `B:beal_klein_iform`
      STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[beal_klein_mask_test; GSYM beal_klein_initial_index;
    GSYM BEAL_KLEIN_INITIAL_SCANNED_IDX_EQ] THEN
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_SCANNED_EACH]);;

let BEAL_KLEIN_INITIAL_SCANNED_OBSTRUCTION = prove
 (`!n p k mask left right A v w.
        beal_klein_initial_scanned (n,p,k,mask,left,right) A /\
          beal_klein_initial_integral A /\
        beal_klein_initial_primitive (beal_klein_ivec_cross v w) /\
        beal_klein_initial_flagged n k left
         (beal_klein_initial_index n k (beal_klein_iform_q A v)
           (beal_klein_iform_h A v) (beal_klein_initial_t A v)) /\
        beal_klein_initial_flagged n k right
         (beal_klein_initial_index n k (beal_klein_iform_q A w)
           (beal_klein_iform_h A w) (beal_klein_initial_t A w))
        ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_initial_scanned] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `B:beal_klein_iform`
      STRIP_ASSUME_TAC)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  MP_TAC(SPECL [`n:num`; `p:num`; `k:num`; `mask:num`;
                `left:(beal_klein_iinvdata)list`;
                `right:(beal_klein_iinvdata)list`;
                `A:beal_klein_iform`; `B:beal_klein_iform`]
               BEAL_KLEIN_INITIAL_SCANNED_IDX_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `beal_klein_initial_scan (n,p,k,mask,left,right) B` THEN
  REWRITE_TAC[beal_klein_initial_scan] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`beal_klein_initial_reps n v`; `beal_klein_initial_reps n w`] o
   CONJUNCT2) THEN
  UNDISCH_TAC `beal_klein_initial_valid (n,p,k,mask,left,right)` THEN
  REWRITE_TAC[beal_klein_initial_valid] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_KLEIN_INITIAL_REPS_MEM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`beal_klein_ivec_cross v w`; `p:num`]
      BEAL_KLEIN_INITIAL_PRIMITIVE_NOT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_DIVISIBLE_MODEQ THEN
  ASM_SMT_TAC[BEAL_KLEIN_ISMAP_MODEQ_CROSS; BEAL_KLEIN_INITIAL_REPS_MAP]);;

let BEAL_KLEIN_INITIAL_SWAP = prove
 (`!v w. beal_klein_initial_primitive (beal_klein_ivec_cross v w) ==>
   beal_klein_initial_primitive (beal_klein_ivec_cross w v)`,
  ASM_SMT_TAC[beal_klein_initial_primitive; BEAL_KLEIN_IVEC_CROSS_ANTICOMM;
    BEAL_KLEIN_IVEC_NEG_DOT; BEAL_KLEIN_IVEC_DOT_NEG]);;

(* A row in a list flags its index.                                          *)

let BEAL_KLEIN_INITIAL_LOCAL_FLAGGED_ROW = prove
 (`!n k xs A v (i:int).
        MEM (beal_klein_initial_row A v i) xs
        ==> beal_klein_initial_flagged n k xs
             (beal_klein_initial_index n k (beal_klein_iform_q A v)
               (beal_klein_iform_h A v) (beal_klein_initial_t A v))`,
  ASM_SMT_TAC[beal_klein_initial_row; beal_klein_initial_flagged]);;

(* Legality: first modulo 5 rules out that one of two exceptions has q = 3;  *)
(* then modulo 9 rules out the remaining pairs.                              *)

let BEAL_KLEIN_INITIAL_LEGAL = prove
 (`!A. beal_klein_initial_scanned beal_klein_initial_c4 A /\
   beal_klein_initial_scanned beal_klein_initial_c5 A /\
     beal_klein_initial_scanned beal_klein_initial_c9 A
       ==> beal_klein_initial_legal A`,
  GEN_TAC THEN
  REWRITE_TAC[beal_klein_initial_c4; beal_klein_initial_c5;
              beal_klein_initial_c9] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `beal_klein_initial_integral A` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_INITIAL_SCANNED_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`9`; `3`; `3`; `beal_klein_mask9`;
      `FILTER (\(q:int,h:int,t:int,j:int). ~(q = &3)) beal_klein_exceptions`;
      `FILTER (\(q:int,h:int,t:int,j:int). ~(q = &3))
              beal_klein_exceptions`] THEN
    ASM_SMT_TAC[divides];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_klein_initial_legal] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[beal_klein_allowed; BEAL_KLEIN_INITIAL_SCANNED_OK];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w (i:int) (j:int).
        beal_klein_initial_primitive (beal_klein_ivec_cross v w) /\
        MEM (beal_klein_initial_row A v i) beal_klein_exceptions /\
        MEM (beal_klein_initial_row A w j) beal_klein_exceptions
        ==> ~(beal_klein_iform_q A v = &3)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`5`; `5`; `5`; `beal_klein_mask5`;
      `FILTER (\(q:int,h:int,t:int,j:int). q = &3) beal_klein_exceptions`;
      `beal_klein_exceptions`; `A:beal_klein_iform`;
      `v:beal_klein_ivec`; `w:beal_klein_ivec`]
     BEAL_KLEIN_INITIAL_SCANNED_OBSTRUCTION) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(c ==> p) ==> (~p ==> ~c)`) THEN DISCH_TAC THEN
    CONJ_TAC THEN
    MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_FLAGGED_ROW THENL
     [EXISTS_TAC `i:int`; EXISTS_TAC `j:int`] THEN
    ASM_SIMP_TAC[MEM_FILTER; beal_klein_initial_row];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`9`; `3`; `3`; `beal_klein_mask9`;
    `FILTER (\(q:int,h:int,t:int,j:int). ~(q = &3)) beal_klein_exceptions`;
    `FILTER (\(q:int,h:int,t:int,j:int). ~(q = &3)) beal_klein_exceptions`;
    `A:beal_klein_iform`; `v:beal_klein_ivec`; `w:beal_klein_ivec`]
   BEAL_KLEIN_INITIAL_SCANNED_OBSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_FLAGGED_ROW THENL
   [EXISTS_TAC `i:int`; EXISTS_TAC `j:int`] THEN
  ASM_REWRITE_TAC[MEM_FILTER; beal_klein_initial_row] THEN
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_SWAP]);;

(* ------------------------------------------------------------------------- *)
(* The initial label, and the Bezout correction.                             *)
(* ------------------------------------------------------------------------- *)

let beal_klein_initial_label = new_definition
 `beal_klein_initial_label (u:int) (v:int) (z:int) = (z,v,u pow
   2):beal_klein_ivec`;;

let BEAL_KLEIN_INITIAL_COP = prove
 (`!u v z. beal_klein_solution u v z ==> coprime(u pow 2,v)`,
  REWRITE_TAC[beal_klein_solution; INT_COPRIME_LPOW] THEN SIMP_TAC[]);;

let BEAL_KLEIN_INITIAL_BEZOUT = prove
 (`!u v z. beal_klein_solution u v z ==> coprime(z pow 3,u pow 2)`,
  REWRITE_TAC[beal_klein_solution; INT_COPRIME_LPOW; INT_COPRIME_RPOW;
              ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(u:int) pow 4 + v pow 3 = z pow 7` THEN
  UNDISCH_TAC `coprime(u:int,v)` THEN CONV_TAC INTEGER_RULE);;

(* A common divisor of n and of x rem n divides x.                           *)

let BEAL_KLEIN_INITIAL_LOCAL_DIVIDES_REM = prove
 (`!p n x:int. p divides n /\ p divides (x rem n) ==> p divides x`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`x:int`; `n:int`] INT_DIVISION_SIMP) THEN
  SPEC_TAC(`x rem n`,`r:int`) THEN SPEC_TAC(`x div n`,`d:int`) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_RELEVANT = prove
 (`!n p k mask left right u v z.
        beal_klein_initial_valid (n,p,k,mask,left,right) /\
          beal_klein_solution u v z
        ==> beal_klein_initial_relevant (n,p,k,mask,left,right)
                        (beal_klein_initial_reps n (beal_klein_initial_label u
                          v z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_initial_valid; beal_klein_initial_label;
              beal_klein_initial_reps; beal_klein_initial_relevant] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    SUBGOAL_THEN `((u:int) pow 2) pow 2 + v pow 3 - z pow 7 = &0`
     (fun th -> REWRITE_TAC[th; INT_REM_ZERO]) THEN
    ASM_SMT_TAC[beal_klein_solution];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `(&p:int) divides u pow 2 /\ &p divides v` MP_TAC THENL
     [ASM_SMT_TAC[BEAL_KLEIN_INITIAL_LOCAL_DIVIDES_REM; num_divides];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_KLEIN_INITIAL_COP) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a:int,b) /\ d divides a /\ d divides b ==> d divides &1`)) THEN
    REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    EXISTS_TAC `num_of_int(u rem &n)` THEN
    SUBGOAL_THEN `&(num_of_int(u rem &n)):int = u rem &n` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_SUB_REFL; INT_REM_ZERO]]]);;

(* Correct a0 and b0 to exact Bezout coefficients by adding multiples of the *)
(* error; the checker verifies error = 0 modulo n, so the correction         *)
(* preserves the coefficients modulo n (beal_klein_initial_a1, _b1,          *)
(* BEAL_KLEIN_INITIAL_CORRECT, _TENSOR_MAP).                                 *)

let beal_klein_initial_a1 = new_definition
 `beal_klein_initial_a1 (d:beal_klein_ivec) (r:int) = beal_klein_initial_a0 d
   + beal_klein_initial_error d * r`;;

let beal_klein_initial_b1 = new_definition
 `beal_klein_initial_b1 (d:beal_klein_ivec) (s:int) = beal_klein_initial_b0 d
   + beal_klein_initial_error d * s`;;

let BEAL_KLEIN_INITIAL_CORRECT = prove
 (`!h t j r s.
        r * h pow 3 + s * j = &1
        ==> beal_klein_initial_a1 (h,t,j) r * h pow 3 + beal_klein_initial_b1
          (h,t,j) s * j = &1`,
  REWRITE_TAC[beal_klein_initial_a1; beal_klein_initial_b1;
              beal_klein_initial_error] THEN CONV_TAC INT_RING);;

(* A tool: congruences along the structure of two expressions of the same    *)
(* shape.                                                                    *)

let BEAL_KLEIN_INITIAL_LOCAL_CONG_NEG = prove
 (`!(n:int) x y. (x == y) (mod n) ==> (--x == --y) (mod n)`,
  CONV_TAC INTEGER_RULE);;

let rec BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC gl =
 (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
  MATCH_ACCEPT_TAC INT_CONG_REFL ORELSE
  (MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN
   BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC) ORELSE
  (MATCH_MP_TAC INT_CONG_SUB THEN CONJ_TAC THEN
   BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC) ORELSE
  (MATCH_MP_TAC INT_CONG_MUL THEN CONJ_TAC THEN
   BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC) ORELSE
  (MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_CONG_NEG THEN
   BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC) ORELSE
  (MATCH_MP_TAC INT_CONG_POW THEN BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC)) gl;;

let BEAL_KLEIN_INITIAL_TENSOR_MAP = prove
 (`!n d r s.
        0 < n /\ &n divides beal_klein_initial_error (beal_klein_initial_reps
          n d)
        ==> beal_klein_iform_modeq (&n) (beal_klein_initial_tensor n
          (beal_klein_initial_reps n d))
                      (beal_klein_iinvdata_mainform (beal_klein_initial_start
                        d) (beal_klein_initial_a1 d r) (beal_klein_initial_b1
                          d s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `h:int`; `t:int`; `j:int`; `r:int`; `s:int`] THEN
  REWRITE_TAC[beal_klein_initial_reps] THEN
  SUBGOAL_THEN
   `(h rem &n == h) (mod &n) /\ (t rem &n == t) (mod &n) /\
    (j rem &n == j) (mod &n)`
  MP_TAC THENL [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
  SPEC_TAC(`j rem &n`,`j':int`) THEN SPEC_TAC(`t rem &n`,`t':int`) THEN
  SPEC_TAC(`h rem &n`,`h':int`) THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_klein_initial_tensor] THEN
  MATCH_MP_TAC BEAL_KLEIN_ISMAP_MODEQ_MAINFORM THEN
  REWRITE_TAC[INT_CONG_LREM; beal_klein_initial_a1;
              beal_klein_initial_b1] THEN
  SUBGOAL_THEN `(beal_klein_initial_error (h,t,j) == &0) (mod &n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN
    EXISTS_TAC `beal_klein_initial_error (h',t',j')` THEN
    ASM_REWRITE_TAC[INT_CONG_0_DIVIDES] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
    REWRITE_TAC[beal_klein_initial_error; beal_klein_initial_a0;
                beal_klein_initial_b0] THEN
    BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_klein_initial_start; beal_klein_iinvdata_modeq;
      INT_CONG_REFL];
    MATCH_MP_TAC(INTEGER_RULE
     `(a' == a) (mod n) /\ (e == &0) (mod n)
      ==> (a':int == a + e * r) (mod n)`) THEN
    ASM_REWRITE_TAC[beal_klein_initial_a0] THEN
    BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC;
    MATCH_MP_TAC(INTEGER_RULE
     `(a' == a) (mod n) /\ (e == &0) (mod n)
      ==> (a':int == a + e * r) (mod n)`) THEN
    ASM_REWRITE_TAC[beal_klein_initial_b0; beal_klein_initial_a0] THEN
    BEAL_KLEIN_INITIAL_LOCAL_CONG_TAC]);;

let BEAL_KLEIN_INITIAL_SCANNED = prove
 (`!n p k mask left right u v z a b.
        beal_klein_initial_check (n,p,k,mask,left,right) /\
        beal_klein_initial_valid (n,p,k,mask,left,right) /\
          beal_klein_solution u v z
        ==> beal_klein_initial_scanned (n,p,k,mask,left,right)
             (beal_klein_iinvdata_mainform (beal_klein_initial_initial u v z)
               (beal_klein_initial_a1 (beal_klein_initial_label u v z) a)
                 (beal_klein_initial_b1 (beal_klein_initial_label u v z) b))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_klein_initial_scanned] THEN
  EXISTS_TAC
   `beal_klein_initial_tensor n
     (beal_klein_initial_reps n (beal_klein_initial_label u v z))` THEN
  SUBGOAL_THEN `0 < n` ASSUME_TAC THENL
   [UNDISCH_TAC `beal_klein_initial_valid (n,p,k,mask,left,right)` THEN
    SIMP_TAC[beal_klein_initial_valid];
    ALL_TAC] THEN
  UNDISCH_TAC `beal_klein_initial_check (n,p,k,mask,left,right)` THEN
  REWRITE_TAC[beal_klein_initial_check] THEN
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_REPS_MEM; BEAL_KLEIN_INITIAL_RELEVANT;
    beal_klein_initial_initial; beal_klein_initial_label;
    beal_klein_initial_start; BEAL_KLEIN_INITIAL_TENSOR_MAP]);;

(* The local goal, with the three checks cited (used in                      *)
(* BEAL_KLEIN_INITIAL_SETUP of Beal/beal_klein_initial_global.ml).           *)

let BEAL_KLEIN_INITIAL_LOCAL_GOAL = prove
 (`!u v z.
            beal_klein_solution u v z
            ==> ?(a:int) (b:int).
                    a * z pow 3 + b * u pow 2 = &1 /\
                    beal_klein_initial_legal
                     (beal_klein_iinvdata_mainform
                       (beal_klein_initial_initial u v z) a b)`,
  MP_TAC(CONJ BEAL_KLEIN_INITIAL_LOCAL_CHECK4
          (CONJ BEAL_KLEIN_INITIAL_LOCAL_CHECK5
                BEAL_KLEIN_INITIAL_LOCAL_CHECK9)) THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_KLEIN_INITIAL_BEZOUT) THEN
  REWRITE_TAC[int_coprime; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int`; `s:int`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`beal_klein_initial_a1 (beal_klein_initial_label u v z) r`;
    `beal_klein_initial_b1 (beal_klein_initial_label u v z) s`] THEN
  ASM_SMT_TAC[beal_klein_initial_label; BEAL_KLEIN_INITIAL_CORRECT;
    BEAL_KLEIN_INITIAL_LEGAL; beal_klein_initial_c4; beal_klein_initial_c5;
    beal_klein_initial_c9; BEAL_KLEIN_INITIAL_SCANNED;
    BEAL_KLEIN_INITIAL_VALID_CONFIGS]);;

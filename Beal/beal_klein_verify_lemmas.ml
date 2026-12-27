(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): lemmas for the certificate check    *)
(* (Beal/beal_klein_verify.ml).                                              *)
(*                                                                           *)
(* The check of the 2491 certificates is a proof by inference, so it is      *)
(* first reduced to small numbers by the lemmas of this file:                *)
(* - the behaviour of q, h, t9 under a change of basis of the tensor and     *)
(*   under scaling, over int (over real, with a weight g, these are          *)
(*   BEAL_KLEIN_FORM_PAIR_CHANGE, BEAL_KLEIN_MIXED_DET,                      *)
(*   BEAL_KLEIN_FORM_H_CHANGE, _G3_CHANGE, _T9_CHANGE of                     *)
(*   Beal/beal_klein_physical_covariance.ml; they are proved here again over *)
(*   int with weight 1, from the identities of Beal/beal_klein_linear.ml):   *)
(*   BEAL_KLEIN_VERIFY_Q_PULL, _H_PULL, _T9_PULL, _Q_SCALE, _H_SCALE,        *)
(*   _T9_SCALE;                                                              *)
(* - BEAL_KLEIN_VERIFY_PTEST: if g * pull A P = r^4 * B and                  *)
(*   dc * det P * d = r^3 * n then the test of the certificate at the vector *)
(*   P w / (r s) in the chart (A,dc) is the test beal_klein_verify_ptest of  *)
(*   the tensor B at w, in which neither dc nor r occurs;                    *)
(* - lemmas on the arithmetic of integer literals and on congruences used    *)
(*   by the evaluation tools of Beal/beal_klein_verify_tools.ml.             *)
(*                                                                           *)
(* Priority: int.                                                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;
needs "Beal/beal_klein_frame.ml";;
needs "Beal/beal_klein_params.ml";;
needs "Beal/beal_klein_certificate.ml";;
needs "Beal/beal_klein_linear.ml";;

prioritize_num();;
prioritize_int();;

let BEAL_KLEIN_VERIFY_IFORM_DEFS =
 [beal_klein_iform_pull; beal_klein_iform_eval; beal_klein_iform_q;
  beal_klein_iform_pair; beal_klein_iform_partial_x;
  beal_klein_iform_partial_y; beal_klein_iform_partial_z;
  beal_klein_iform_bigm; beal_klein_iform_h; beal_klein_iform_g3;
  beal_klein_iform_t9; beal_klein_iform_scale];;

let BEAL_KLEIN_VERIFY_EXPAND_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_VERIFY_IFORM_DEFS @ BEAL_KLEIN_IMAT_DEFS @
              BEAL_KLEIN_IVEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC;;

let BEAL_KLEIN_VERIFY_RING_TAC =
  BEAL_KLEIN_VERIFY_EXPAND_TAC THEN CONV_TAC INT_RING;;

(* The pairing of the pulled-back tensor (BEAL_KLEIN_FORM_PAIR_CHANGE over   *)
(* int, weight 1).                                                           *)

let BEAL_KLEIN_VERIFY_PAIR_PULL = prove
 (`!A X u v.
        beal_klein_iform_pair (beal_klein_iform_pull A X) u v =
        beal_klein_imat_mul (beal_klein_imat_mul (beal_klein_imat_transpose X)
          (beal_klein_iform_pair A (beal_klein_imat_mulvec X u)
            (beal_klein_imat_mulvec X v))) X`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_Q_PULL = prove
 (`!A X u. beal_klein_iform_q (beal_klein_iform_pull A X) u =
           beal_klein_iform_q A (beal_klein_imat_mulvec X u)`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_BIGM_PULL = prove
 (`!A X u.
        beal_klein_iform_bigm (beal_klein_iform_pull A X) u =
        beal_klein_imat_mul (beal_klein_imat_mul (beal_klein_imat_transpose X)
          (beal_klein_iform_bigm A (beal_klein_imat_mulvec X u))) X`,
  REWRITE_TAC[beal_klein_iform_bigm; BEAL_KLEIN_VERIFY_PAIR_PULL]);;

let BEAL_KLEIN_VERIFY_H_PULL = prove
 (`!A X u. beal_klein_iform_h (beal_klein_iform_pull A X) u =
           beal_klein_imat_det X pow 2 *
           beal_klein_iform_h A (beal_klein_imat_mulvec X u)`,
  ASM_SMT_TAC[beal_klein_iform_h; BEAL_KLEIN_VERIFY_BIGM_PULL;
    BEAL_KLEIN_IMAT_DET_MUL; BEAL_KLEIN_IMAT_DET_TRANSPOSE]);;

(* The partial matrices are pairings with the unit vectors.                  *)

let BEAL_KLEIN_VERIFY_PARTIAL_PAIR = prove
 (`(!A v. beal_klein_iform_partial_x A v =
          beal_klein_iform_pair A v (&1,&0,&0)) /\
   (!A v. beal_klein_iform_partial_y A v =
          beal_klein_iform_pair A v (&0,&1,&0)) /\
   (!A v. beal_klein_iform_partial_z A v =
          beal_klein_iform_pair A v (&0,&0,&1))`,
  REPEAT CONJ_TAC THEN BEAL_KLEIN_VERIFY_RING_TAC);;

(* X * adj(X^T M X) * X^T = det(X)^2 adj(M), over int.                       *)

let BEAL_KLEIN_VERIFY_SANDWICH_LEMMA = prove
 (`!X S. beal_klein_imat_mul
          (beal_klein_imat_mul X
            (beal_klein_imat_mul (beal_klein_imat_adj X)
              (beal_klein_imat_mul S
                (beal_klein_imat_adj (beal_klein_imat_transpose X)))))
          (beal_klein_imat_transpose X) =
         beal_klein_imat_scale (beal_klein_imat_det X pow 2) S`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_SANDWICH = prove
 (`!X M. beal_klein_imat_mul
          (beal_klein_imat_mul X
            (beal_klein_imat_adj
              (beal_klein_imat_mul
                (beal_klein_imat_mul (beal_klein_imat_transpose X) M) X)))
          (beal_klein_imat_transpose X) =
         beal_klein_imat_scale (beal_klein_imat_det X pow 2)
          (beal_klein_imat_adj M)`,
  REWRITE_TAC[BEAL_KLEIN_IMAT_ADJ_MUL; BEAL_KLEIN_VERIFY_SANDWICH_LEMMA]);;

(* tr(S X^T N X) = tr(X S X^T N) in the form of the dot of matrices.         *)

let BEAL_KLEIN_VERIFY_TRACE = prove
 (`!S X N.
        beal_klein_imat_dot (beal_klein_imat_transpose S)
          (beal_klein_imat_mul
            (beal_klein_imat_mul (beal_klein_imat_transpose X) N) X) =
        beal_klein_imat_dot
          (beal_klein_imat_transpose
            (beal_klein_imat_mul (beal_klein_imat_mul X S)
              (beal_klein_imat_transpose X))) N`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_DOT_SCALE = prove
 (`!c S N. beal_klein_imat_dot
             (beal_klein_imat_transpose (beal_klein_imat_scale c S)) N =
           c * beal_klein_imat_dot (beal_klein_imat_transpose S) N`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

(* BEAL_KLEIN_MIXED_DET over int (weight 1).                                 *)

let BEAL_KLEIN_VERIFY_MIXED = prove
 (`!X M N.
        beal_klein_imat_dot
          (beal_klein_imat_transpose
            (beal_klein_imat_adj
              (beal_klein_imat_mul
                (beal_klein_imat_mul (beal_klein_imat_transpose X) M) X)))
          (beal_klein_imat_mul
            (beal_klein_imat_mul (beal_klein_imat_transpose X) N) X) =
        beal_klein_imat_det X pow 2 *
        beal_klein_imat_dot
          (beal_klein_imat_transpose (beal_klein_imat_adj M)) N`,
  REWRITE_TAC[BEAL_KLEIN_VERIFY_TRACE; BEAL_KLEIN_VERIFY_SANDWICH;
              BEAL_KLEIN_VERIFY_DOT_SCALE]);;

(* Linearity of the pairing in its last argument, in the dot of matrices.    *)

let BEAL_KLEIN_VERIFY_DOT_PAIR = prove
 (`!S A v wx wy wz.
        beal_klein_imat_dot S (beal_klein_iform_pair A v (wx,wy,wz)) =
        wx * beal_klein_imat_dot S (beal_klein_iform_partial_x A v) +
        wy * beal_klein_imat_dot S (beal_klein_iform_partial_y A v) +
        wz * beal_klein_imat_dot S (beal_klein_iform_partial_z A v)`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

(* g3 in terms of pairings with the unit vectors.                            *)

let BEAL_KLEIN_VERIFY_G3_ALT = prove
 (`!B u. beal_klein_iform_g3 B u =
         (--(beal_klein_imat_dot
              (beal_klein_imat_transpose
                (beal_klein_imat_adj (beal_klein_iform_bigm B u)))
              (beal_klein_iform_pair B u (&1,&0,&0))),
          --(beal_klein_imat_dot
              (beal_klein_imat_transpose
                (beal_klein_imat_adj (beal_klein_iform_bigm B u)))
              (beal_klein_iform_pair B u (&0,&1,&0))),
          --(beal_klein_imat_dot
              (beal_klein_imat_transpose
                (beal_klein_imat_adj (beal_klein_iform_bigm B u)))
              (beal_klein_iform_pair B u (&0,&0,&1))))`,
  REWRITE_TAC[beal_klein_iform_g3; BEAL_KLEIN_VERIFY_PARTIAL_PAIR]);;

(* BEAL_KLEIN_FORM_G3_CHANGE over int (weight 1).                            *)

let BEAL_KLEIN_VERIFY_G3_PULL = prove
 (`!A X u.
        beal_klein_iform_g3 (beal_klein_iform_pull A X) u =
        beal_klein_ivec_scale (beal_klein_imat_det X pow 2)
         (beal_klein_imat_mulvec (beal_klein_imat_transpose X)
           (beal_klein_iform_g3 A (beal_klein_imat_mulvec X u)))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`ax:int`; `ay:int`; `az:int`; `bx:int`; `by:int`; `bz:int`;
    `cx:int`; `cy:int`; `cz:int`; `ux:int`; `uy:int`; `uz:int`] THEN
  GEN_REWRITE_TAC LAND_CONV [BEAL_KLEIN_VERIFY_G3_ALT] THEN
  REWRITE_TAC[BEAL_KLEIN_VERIFY_PAIR_PULL; BEAL_KLEIN_VERIFY_BIGM_PULL;
    BEAL_KLEIN_VERIFY_MIXED; BEAL_KLEIN_IMAT_MULVEC_E1; BEAL_KLEIN_IMAT_MULVEC_E2;
    BEAL_KLEIN_IMAT_MULVEC_E3] THEN
  REWRITE_TAC[BEAL_KLEIN_VERIFY_DOT_PAIR] THEN
  REWRITE_TAC[beal_klein_iform_g3; BEAL_KLEIN_IMAT_TRANSPOSE_MULVEC;
              beal_klein_ivec_dot; beal_klein_ivec_scale; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

(* BEAL_KLEIN_FORM_T9_CHANGE over int (weight 1).                            *)

let BEAL_KLEIN_VERIFY_T9_PULL = prove
 (`!A X u. beal_klein_iform_t9 (beal_klein_iform_pull A X) u =
           beal_klein_imat_det X pow 6 *
           beal_klein_iform_t9 A (beal_klein_imat_mulvec X u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_iform_t9; BEAL_KLEIN_VERIFY_G3_PULL;
    BEAL_KLEIN_VERIFY_BIGM_PULL; BEAL_KLEIN_IMAT_MULVEC_SCALE;
    BEAL_KLEIN_IVEC_SCALE_DOT; BEAL_KLEIN_IVEC_DOT_SCALE;
    GSYM BEAL_KLEIN_IMAT_DOT_MULVEC] THEN
  ASM_SMT_TAC[BEAL_KLEIN_IMAT_MULVEC_MULVEC; BEAL_KLEIN_VERIFY_SANDWICH;
    BEAL_KLEIN_IMAT_SCALE_MULVEC; BEAL_KLEIN_IVEC_DOT_SCALE]);;

(* Scaling of the tensor.                                                    *)

let BEAL_KLEIN_VERIFY_Q_SCALE = prove
 (`!s B w. beal_klein_iform_q (beal_klein_iform_scale s B) w =
           s * beal_klein_iform_q B w`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_PAIR_SCALE = prove
 (`!s B u v. beal_klein_iform_pair (beal_klein_iform_scale s B) u v =
             beal_klein_imat_scale s (beal_klein_iform_pair B u v)`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_BIGM_SCALE = prove
 (`!s B u. beal_klein_iform_bigm (beal_klein_iform_scale s B) u =
           beal_klein_imat_scale s (beal_klein_iform_bigm B u)`,
  REWRITE_TAC[beal_klein_iform_bigm; BEAL_KLEIN_VERIFY_PAIR_SCALE]);;

let BEAL_KLEIN_VERIFY_H_SCALE = prove
 (`!s B w. beal_klein_iform_h (beal_klein_iform_scale s B) w =
           s pow 3 * beal_klein_iform_h B w`,
  ASM_SMT_TAC[beal_klein_iform_h; BEAL_KLEIN_VERIFY_BIGM_SCALE;
    BEAL_KLEIN_IMAT_DET_SCALE]);;

let BEAL_KLEIN_VERIFY_DOT_SCALE2 = prove
 (`!a b S N. beal_klein_imat_dot (beal_klein_imat_scale a S)
                                 (beal_klein_imat_scale b N) =
             (a * b) * beal_klein_imat_dot S N`,
  BEAL_KLEIN_VERIFY_RING_TAC);;

let BEAL_KLEIN_VERIFY_G3_SCALE = prove
 (`!s B w. beal_klein_iform_g3 (beal_klein_iform_scale s B) w =
           beal_klein_ivec_scale (s pow 3) (beal_klein_iform_g3 B w)`,
  ASM_SMT_TAC[BEAL_KLEIN_VERIFY_G3_ALT; BEAL_KLEIN_VERIFY_PAIR_SCALE;
    BEAL_KLEIN_VERIFY_BIGM_SCALE; BEAL_KLEIN_IMAT_ADJ_SCALE;
    BEAL_KLEIN_IMAT_TRANSPOSE_SCALE; BEAL_KLEIN_VERIFY_DOT_SCALE2;
    beal_klein_ivec_scale]);;

let BEAL_KLEIN_VERIFY_T9_SCALE = prove
 (`!s B w. beal_klein_iform_t9 (beal_klein_iform_scale s B) w =
           s pow 8 * beal_klein_iform_t9 B w`,
  ASM_SMT_TAC[beal_klein_iform_t9; BEAL_KLEIN_VERIFY_G3_SCALE;
    BEAL_KLEIN_VERIFY_BIGM_SCALE; BEAL_KLEIN_IMAT_ADJ_SCALE;
    BEAL_KLEIN_IMAT_MULVEC_SCALE; BEAL_KLEIN_IMAT_SCALE_MULVEC;
    BEAL_KLEIN_IVEC_SCALE_DOT; BEAL_KLEIN_IVEC_DOT_SCALE]);;

(* The test in a pulled-back chart: the tensor B with                        *)
(* g * pull A P = r^4 * B and the volume equation dc * det P * d = r^3 * n.  *)

let beal_klein_verify_ptest = new_definition
 `beal_klein_verify_ptest (B:beal_klein_iform) (g:int) (n:int) (d:int)
        (s:int) (w:beal_klein_ivec) <=>
        (g * s pow 4) divides (&3 * beal_klein_iform_q B w) /\
        (g pow 3 * n pow 2 * s pow 6) divides
        (d pow 2 * beal_klein_iform_h B w) /\
        (&9 * g pow 8 * n pow 6 * s pow 14) divides
        (&12 * d pow 6 * beal_klein_iform_t9 B w)`;;

let BEAL_KLEIN_VERIFY_DIVIDES_CANCEL = prove
 (`!c a b:int. ~(c = &0) ==> ((c * a) divides (c * b) <=> a divides b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` MP_TAC) THEN
    DISCH_THEN(fun th -> EXISTS_TAC `k:int` THEN MP_TAC th) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    REWRITE_TAC[int_divides] THEN
    ASM_SMT_TAC[]]);;

let BEAL_KLEIN_VERIFY_DIVIDES_TRANSFER = prove
 (`!c a b a' b':int.
        ~(c = &0) /\ c * a = a' /\ c * b = b'
        ==> (a divides b <=> a' divides b')`,
  ASM_SMT_TAC[BEAL_KLEIN_VERIFY_DIVIDES_CANCEL]);;

let BEAL_KLEIN_VERIFY_PTEST = prove
 (`!A dc P r B g n d w s.
        ~(r = &0) /\ ~(n = &0) /\ ~(g = &0) /\
        dc * beal_klein_imat_det P * d = r pow 3 * n /\
        beal_klein_iform_scale g (beal_klein_iform_pull A P) =
        beal_klein_iform_scale (r pow 4) B
        ==> (beal_klein_elimination_test (A,dc) (beal_klein_imat_mulvec P w)
               (r * s) (&1) <=>
             beal_klein_verify_ptest B g n d s w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `g * beal_klein_iform_q A (beal_klein_imat_mulvec P w) =
    r pow 4 * beal_klein_iform_q B w /\
    g pow 3 * beal_klein_imat_det P pow 2 *
    beal_klein_iform_h A (beal_klein_imat_mulvec P w) =
    r pow 12 * beal_klein_iform_h B w /\
    g pow 8 * beal_klein_imat_det P pow 6 *
    beal_klein_iform_t9 A (beal_klein_imat_mulvec P w) =
    r pow 32 * beal_klein_iform_t9 B w`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_VERIFY_Q_SCALE; BEAL_KLEIN_VERIFY_H_SCALE;
     BEAL_KLEIN_VERIFY_T9_SCALE; BEAL_KLEIN_VERIFY_Q_PULL;
     BEAL_KLEIN_VERIFY_H_PULL; BEAL_KLEIN_VERIFY_T9_PULL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(beal_klein_imat_det P = &0) /\ ~(d = &0) /\ ~(dc = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[beal_klein_elimination_test; beal_klein_verify_ptest] THEN
  BINOP_TAC THENL
   [TRANS_TAC EQ_TRANS `(r pow 4 * (g * s pow 4)) divides (r pow 4 * (-- &3 *
      beal_klein_iform_q B w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_KLEIN_VERIFY_DIVIDES_TRANSFER THEN
      EXISTS_TAC `g:int` THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[BEAL_KLEIN_VERIFY_DIVIDES_CANCEL; INT_POW_EQ_0; INT_MUL_LNEG;
        INT_DIVIDES_RNEG]];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [TRANS_TAC EQ_TRANS `(r pow 12 * (g pow 3 * n pow 2 * s pow 6)) divides (r pow
      12 * (d pow 2 * beal_klein_iform_h B w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_KLEIN_VERIFY_DIVIDES_TRANSFER THEN
      EXISTS_TAC `g pow 3 * beal_klein_imat_det P pow 2 * d pow 2` THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (let tm = `n:int` in fun th ->
          free_in tm (concl th) && is_eq (concl th))) THEN
        CONV_TAC INT_RING;
        FIRST_X_ASSUM(MP_TAC o check (free_in `beal_klein_iform_h` o concl)) THEN
        CONV_TAC INT_RING];
      ASM_SIMP_TAC[BEAL_KLEIN_VERIFY_DIVIDES_CANCEL; INT_POW_EQ_0]];
    TRANS_TAC EQ_TRANS `(r pow 32 * (&9 * g pow 8 * n pow 6 * s pow 14)) divides (r
      pow 32 * (&12 * d pow 6 * beal_klein_iform_t9 B w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_KLEIN_VERIFY_DIVIDES_TRANSFER THEN
      EXISTS_TAC `g pow 8 * beal_klein_imat_det P pow 6 * d pow 6` THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (let tm = `n:int` in fun th ->
          free_in tm (concl th) && is_eq (concl th))) THEN
        CONV_TAC INT_RING;
        FIRST_X_ASSUM(MP_TAC o check (free_in `beal_klein_iform_t9` o concl)) THEN
        CONV_TAC INT_RING];
      ASM_SIMP_TAC[BEAL_KLEIN_VERIFY_DIVIDES_CANCEL; INT_POW_EQ_0]]]);;

(* ------------------------------------------------------------------------- *)
(* The tests from congruences of the three values.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VERIFY_CONG_DIVIDES = prove
 (`(!X x n c:int. (X == x) (mod n) /\ n divides (c * x)
                  ==> n divides (c * X)) /\
   (!X x n:int. (X == x) (mod n) /\ n divides x ==> n divides X)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK = prove
 (`(!X x m n c:int.
        (X == x) (mod m) /\ m divides n /\ n divides (c * X)
        ==> m divides (c * x)) /\
   (!X x m n:int.
        (X == x) (mod m) /\ m divides n /\ n divides X ==> m divides x)`,
  CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_VERIFY_PTEST_PASS = prove
 (`!B g n d s w q0 h0 t0 n1 n2 n3.
        (beal_klein_iform_q B w == q0) (mod n1) /\
        (beal_klein_iform_h B w == h0) (mod n2) /\
        (beal_klein_iform_t9 B w == t0) (mod n3) /\
        g * s pow 4 = n1 /\
        g pow 3 * n pow 2 * s pow 6 = n2 /\
        &9 * g pow 8 * n pow 6 * s pow 14 = n3 /\
        n1 divides (&3 * q0) /\
        n2 divides (d pow 2 * h0) /\
        n3 divides ((&12 * d pow 6) * t0)
        ==> beal_klein_verify_ptest B g n d s w`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_klein_verify_ptest;
    INT_ARITH `&12 * a * b:int = (&12 * a) * b`; BEAL_KLEIN_VERIFY_CONG_DIVIDES]);;

let BEAL_KLEIN_VERIFY_PTEST_FAIL_Q = prove
 (`!B g n d s w q0 m.
        (beal_klein_iform_q B w == q0) (mod m) /\
        m divides (g * s pow 4) /\ ~(m divides (&3 * q0))
        ==> ~(beal_klein_verify_ptest B g n d s w)`,
  ASM_SMT_TAC[beal_klein_verify_ptest; BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK]);;

let BEAL_KLEIN_VERIFY_PTEST_FAIL_H = prove
 (`!B g n d s w h0 m.
        (beal_klein_iform_h B w == h0) (mod m) /\
        m divides (g pow 3 * n pow 2 * s pow 6) /\
        ~(m divides (d pow 2 * h0))
        ==> ~(beal_klein_verify_ptest B g n d s w)`,
  ASM_SMT_TAC[beal_klein_verify_ptest; BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK]);;

let BEAL_KLEIN_VERIFY_PTEST_FAIL_T = prove
 (`!B g n d s w t0 m.
        (beal_klein_iform_t9 B w == t0) (mod m) /\
        m divides (&9 * g pow 8 * n pow 6 * s pow 14) /\
        ~(m divides ((&12 * d pow 6) * t0))
        ==> ~(beal_klein_verify_ptest B g n d s w)`,
  REWRITE_TAC[beal_klein_verify_ptest;
              INT_ARITH `&12 * a * b:int = (&12 * a) * b`] THEN
  ASM_SMT_TAC[BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK]);;

let BEAL_KLEIN_VERIFY_TEST_PASS = prove
 (`!A d z r s q0 h0 t0 n1 n2 n3.
        (beal_klein_iform_q A z == q0) (mod n1) /\
        (beal_klein_iform_h A z == h0) (mod n2) /\
        (beal_klein_iform_t9 A z == t0) (mod n3) /\
        r pow 4 * s = n1 /\
        d pow 2 * r pow 6 * s = n2 /\
        &9 * d pow 6 * r pow 14 * s = n3 /\
        n1 divides (-- &3 * q0) /\
        n2 divides h0 /\
        n3 divides (&12 * t0)
        ==> beal_klein_elimination_test (A,d) z r s`,
  ASM_SIMP_TAC[beal_klein_elimination_test; BEAL_KLEIN_VERIFY_CONG_DIVIDES]);;

let BEAL_KLEIN_VERIFY_TEST_FAIL_Q = prove
 (`!A d z r s q0 m.
        (beal_klein_iform_q A z == q0) (mod m) /\
        m divides (r pow 4 * s) /\ ~(m divides (-- &3 * q0))
        ==> ~(beal_klein_elimination_test (A,d) z r s)`,
  ASM_SMT_TAC[beal_klein_elimination_test; BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK]);;

let BEAL_KLEIN_VERIFY_TEST_FAIL_H = prove
 (`!A d z r s h0 m.
        (beal_klein_iform_h A z == h0) (mod m) /\
        m divides (d pow 2 * r pow 6 * s) /\ ~(m divides h0)
        ==> ~(beal_klein_elimination_test (A,d) z r s)`,
  ASM_SMT_TAC[beal_klein_elimination_test; BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK]);;

let BEAL_KLEIN_VERIFY_TEST_FAIL_T = prove
 (`!A d z r s t0 m.
        (beal_klein_iform_t9 A z == t0) (mod m) /\
        m divides (&9 * d pow 6 * r pow 14 * s) /\ ~(m divides (&12 * t0))
        ==> ~(beal_klein_elimination_test (A,d) z r s)`,
  ASM_SMT_TAC[beal_klein_elimination_test; BEAL_KLEIN_VERIFY_CONG_DIVIDES_BACK]);;

(* ------------------------------------------------------------------------- *)
(* The three kinds of certificate.                                           *)
(* ------------------------------------------------------------------------- *)

(* A good prime, when the three values of the chart are known up to the      *)
(* volume: q = kk, h = d^2 hh, t9 = 9 d^6 tt.                                *)

let BEAL_KLEIN_VERIFY_GOOD_STRUCT = prove
 (`!A d z p kk hh tt.
        ~(d = &0) /\ prime p /\ 5 <= p /\ ~(p = 7) /\
        beal_klein_iform_q A z = kk /\
        beal_klein_iform_h A z = d pow 2 * hh /\
        beal_klein_iform_t9 A z = &9 * d pow 6 * tt /\
        &p divides (&3 * kk) /\ &p divides hh /\ &p divides (&12 * tt) /\
        (~(&p pow 4 divides (&3 * kk)) \/ ~(&p pow 6 divides hh) \/
         ~(&p pow 14 divides (&12 * tt)))
        ==> beal_klein_elimination_good (A,d) p z`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_klein_elimination_good; beal_klein_elimination_test;
                  INT_POW_ONE; INT_MUL_LID; INT_MUL_RID] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_MUL_LNEG; INT_DIVIDES_RNEG];
      UNDISCH_TAC `&p divides hh` THEN CONV_TAC INTEGER_RULE;
      UNDISCH_TAC `&p divides &12 * tt` THEN
      SPEC_TAC(`&9:int`,`c:int`) THEN SPEC_TAC(`&12:int`,`e:int`) THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN ASSUME_TAC)) THENL
   [ASM_SIMP_TAC[INT_MUL_LNEG; INT_DIVIDES_RNEG];
    ASM_SMT_TAC[BEAL_KLEIN_VERIFY_DIVIDES_CANCEL; INT_POW_EQ_0];
    DISJ2_TAC THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[INT_ARITH `&9 * d pow 6 * x:int = (&9 * d pow 6) * x /\ &12 * (&9
      * d pow 6) * tt = (&9 * d pow 6) * (&12 * tt)`;
      BEAL_KLEIN_VERIFY_DIVIDES_CANCEL; INT_POW_EQ_0; INT_ENTIRE; INT_OF_NUM_EQ;
      ARITH_EQ]]);;

(* An obstruction certificate, through the pulled-back tensor B.             *)

let BEAL_KLEIN_VERIFY_BASIS_ALT = prove
 (`!A dc P r n d.
        beal_klein_elimination_basis (A,dc) (P,r) n d <=>
        ~(r = &0) /\
        dc * beal_klein_imat_det P * d = r pow 3 * n /\
        beal_klein_elimination_test (A,dc)
          (beal_klein_imat_mulvec P (&1,&0,&0)) r (&1) /\
        beal_klein_elimination_test (A,dc)
          (beal_klein_imat_mulvec P (&0,&1,&0)) r (&1) /\
        beal_klein_elimination_test (A,dc)
          (beal_klein_imat_mulvec P (&0,&0,&1)) r (&1)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM;
    beal_klein_elimination_basis; BEAL_KLEIN_IMAT_MULVEC_E1;
    BEAL_KLEIN_IMAT_MULVEC_E2; BEAL_KLEIN_IMAT_MULVEC_E3]);;

let BEAL_KLEIN_VERIFY_BASIS = prove
 (`!A dc P r B g n d.
        ~(r = &0) /\ ~(n = &0) /\ ~(g = &0) /\
        dc * beal_klein_imat_det P * d = r pow 3 * n /\
        beal_klein_iform_scale g (beal_klein_iform_pull A P) =
        beal_klein_iform_scale (r pow 4) B /\
        beal_klein_verify_ptest B g n d (&1) (&1,&0,&0) /\
        beal_klein_verify_ptest B g n d (&1) (&0,&1,&0) /\
        beal_klein_verify_ptest B g n d (&1) (&0,&0,&1)
        ==> ~(dc = &0) /\ beal_klein_elimination_basis (A,dc) (P,r) n d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[INT_ENTIRE; INT_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:beal_klein_iform`; `dc:int`; `P:beal_klein_imat`; `r:int`;
                 `B:beal_klein_iform`; `g:int`; `n:int`; `d:int`]
        BEAL_KLEIN_VERIFY_PTEST) THEN
  ASM_SMT_TAC[BEAL_KLEIN_VERIFY_BASIS_ALT]);;

let BEAL_KLEIN_VERIFY_BLOCKED = prove
 (`!A dc P r B g n d p.
        ~(r = &0) /\ ~(n = &0) /\ ~(g = &0) /\
        dc * beal_klein_imat_det P * d = r pow 3 * n /\
        beal_klein_iform_scale g (beal_klein_iform_pull A P) =
        beal_klein_iform_scale (r pow 4) B /\
        (!x y z. x < p /\ y < p /\ z < p /\ ~(x = 0 /\ y = 0 /\ z = 0)
                 ==> ~(beal_klein_verify_ptest B g n d (&p) (&x,&y,&z)))
        ==> beal_klein_elimination_blocked (A,dc) (P,r) p`,
  ASM_SIMP_TAC[beal_klein_elimination_blocked; BEAL_KLEIN_VERIFY_PTEST]);;

let BEAL_KLEIN_VERIFY_OBSTRUCTION = prove
 (`!q h t j A dc P r B g n d p.
        beal_klein_elimination_select (q,h,t,j) = (A,dc) /\
        prime p /\ &p divides n /\ ~(&p divides d) /\
        ~(r = &0) /\ ~(n = &0) /\ ~(g = &0) /\
        dc * beal_klein_imat_det P * d = r pow 3 * n /\
        beal_klein_iform_scale g (beal_klein_iform_pull A P) =
        beal_klein_iform_scale (r pow 4) B /\
        beal_klein_verify_ptest B g n d (&1) (&1,&0,&0) /\
        beal_klein_verify_ptest B g n d (&1) (&0,&1,&0) /\
        beal_klein_verify_ptest B g n d (&1) (&0,&0,&1) /\
        (!x y z. x < p /\ y < p /\ z < p /\ ~(x = 0 /\ y = 0 /\ z = 0)
                 ==> ~(beal_klein_verify_ptest B g n d (&p) (&x,&y,&z)))
        ==> beal_klein_elimination_certified (q,h,t,j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_VERIFY_BASIS) THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_VERIFY_BLOCKED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_klein_elimination_certified] THEN
  ASM_SMT_TAC[beal_klein_elimination_obstruction]);;

(* A box certificate: the pulled-back tensor is the model of the box.        *)

let BEAL_KLEIN_VERIFY_BOX = prove
 (`!q h t j A dc P r Ab g d.
        beal_klein_elimination_select (q,h,t,j) = (A,dc) /\
        MEM (Ab,g,d) beal_klein_boxes /\
        ~(r = &0) /\ ~(g = &0) /\
        dc * beal_klein_imat_det P * d = r pow 3 * &1 /\
        beal_klein_iform_scale g (beal_klein_iform_pull A P) =
        beal_klein_iform_scale (r pow 4) Ab /\
        beal_klein_verify_ptest Ab g (&1) d (&1) (&1,&0,&0) /\
        beal_klein_verify_ptest Ab g (&1) d (&1) (&0,&1,&0) /\
        beal_klein_verify_ptest Ab g (&1) d (&1) (&0,&0,&1) /\
        (!x y z. x < 2 /\ y < 2 /\ z < 2 /\ ~(x = 0 /\ y = 0 /\ z = 0)
                 ==> ~(beal_klein_verify_ptest Ab g (&1) d (&2) (&x,&y,&z))) /\
        (!x y z. x < 3 /\ y < 3 /\ z < 3 /\ ~(x = 0 /\ y = 0 /\ z = 0)
                 ==> ~(beal_klein_verify_ptest Ab g (&1) d (&3) (&x,&y,&z)))
        ==> beal_klein_elimination_certified (q,h,t,j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:beal_klein_iform`; `dc:int`; `P:beal_klein_imat`; `r:int`;
                 `Ab:beal_klein_iform`; `g:int`; `&1:int`; `d:int`]
        BEAL_KLEIN_VERIFY_BASIS) THEN
  MP_TAC(ISPECL [`A:beal_klein_iform`; `dc:int`; `P:beal_klein_imat`; `r:int`;
                 `Ab:beal_klein_iform`; `g:int`; `&1:int`; `d:int`; `2`]
        BEAL_KLEIN_VERIFY_BLOCKED) THEN
  MP_TAC(ISPECL [`A:beal_klein_iform`; `dc:int`; `P:beal_klein_imat`; `r:int`;
                 `Ab:beal_klein_iform`; `g:int`; `&1:int`; `d:int`; `3`]
        BEAL_KLEIN_VERIFY_BLOCKED) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_klein_elimination_certified] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`(P:beal_klein_imat,r:int)`; `(Ab:beal_klein_iform,g:int,d:int)`] THEN
  ASM_REWRITE_TAC[beal_klein_elimination_box]);;

(* The finitely many residue vectors of the blocked test.                    *)

let BEAL_KLEIN_VERIFY_EXPAND =
  let mk p =
    let tm = subst [mk_small_numeral p,`p:num`]
     `!x y z. x < p /\ y < p /\ z < p /\ ~(x = 0 /\ y = 0 /\ z = 0)
              ==> ~(R(&x:int,&y:int,&z:int))` in
    let th =
     (REWRITE_CONV[IMP_CONJ; RIGHT_FORALL_IMP_THM] THENC
      EXPAND_CASES_CONV THENC
      ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
      ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
      REWRITE_CONV[ARITH_EQ; CONJ_ASSOC]) tm in
    GEN `R:int#int#int->bool` th in
  map mk [2;3;7];;

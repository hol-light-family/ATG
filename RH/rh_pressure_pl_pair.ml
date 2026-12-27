(* ========================================================================= *)
(* Pairs: sites with intercepts (section Coefficients and powers of the ERH  *)
(* paper), the affine functionals P |-> (site dot P) + b on the momentum     *)
(* plane.                                                                    *)
(*                                                                           *)
(* Encoding. A pair (a site in the plane and an intercept b) is an element   *)
(* of the vector type real^(2,1)finite_sum: a pair is                        *)
(* pastecart site (lift b). Accessors and constructor:                       *)
(* rh_pair_site p = fstcart p, rh_pair_b p = drop(sndcart p),                *)
(* rh_pair_mk x b = pastecart x (lift b).                                    *)
(* The zero, +, -, negation and scalar multiples of pairs are                *)
(* vec 0, +, -, -- and % of the vector type. The value of p at P is          *)
(* rh_pair_eval p P.                                                         *)
(*                                                                           *)
(* The norm of real^(2,1)finite_sum is euclidean (NORM_PASTECART); no        *)
(* statement of this file depends on the norm of a pair (RH_PAIR_LIPSCHITZ   *)
(* uses the norm of the site).                                               *)
(* Arithmetic priority: real (prioritize_real); pairs are annotated.         *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 47 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Representation, accessors, constructor.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_pair_mk = new_definition
 `rh_pair_mk (x:real^2) (b:real) = pastecart x (lift b)`;;

let rh_pair_site = new_definition
 `rh_pair_site (p:real^(2,1)finite_sum) = fstcart p`;;

let rh_pair_b = new_definition
 `rh_pair_b (p:real^(2,1)finite_sum) = drop(sndcart p)`;;

let RH_PAIR_MK_PROJ = prove
 (`(!x b. rh_pair_site (rh_pair_mk x b) = x) /\
   (!x b. rh_pair_b (rh_pair_mk x b) = b) /\
   (!p. rh_pair_mk (rh_pair_site p) (rh_pair_b p) = p)`,
  REWRITE_TAC[rh_pair_mk; rh_pair_site; rh_pair_b; FSTCART_PASTECART;
              SNDCART_PASTECART; LIFT_DROP; PASTECART_FST_SND]);;

(* ------------------------------------------------------------------------- *)
(* The vector operations on sites and intercepts.                            *)
(* ------------------------------------------------------------------------- *)

let RH_PAIR_ZERO_SITE = prove
 (`rh_pair_site (vec 0:real^(2,1)finite_sum) = vec 0`,
  REWRITE_TAC[rh_pair_site; FSTCART_VEC]);;

let RH_PAIR_ZERO_B = prove
 (`rh_pair_b (vec 0:real^(2,1)finite_sum) = &0`,
  REWRITE_TAC[rh_pair_b; SNDCART_VEC; DROP_VEC]);;

let RH_PAIR_ADD_SITE = prove
 (`!p q:real^(2,1)finite_sum.
        rh_pair_site (p + q) = rh_pair_site p + rh_pair_site q`,
  REWRITE_TAC[rh_pair_site; FSTCART_ADD]);;

let RH_PAIR_ADD_B = prove
 (`!p q:real^(2,1)finite_sum. rh_pair_b (p + q) = rh_pair_b p + rh_pair_b q`,
  REWRITE_TAC[rh_pair_b; SNDCART_ADD; DROP_ADD]);;

let RH_PAIR_NEG_SITE = prove
 (`!p:real^(2,1)finite_sum. rh_pair_site (--p) = --(rh_pair_site p)`,
  REWRITE_TAC[rh_pair_site; GSYM FSTCART_NEG]);;

let RH_PAIR_NEG_B = prove
 (`!p:real^(2,1)finite_sum. rh_pair_b (--p) = --(rh_pair_b p)`,
  REWRITE_TAC[rh_pair_b; GSYM SNDCART_NEG; DROP_NEG]);;

let RH_PAIR_SUB_SITE = prove
 (`!p q:real^(2,1)finite_sum.
        rh_pair_site (p - q) = rh_pair_site p - rh_pair_site q`,
  REWRITE_TAC[rh_pair_site; FSTCART_SUB]);;

let RH_PAIR_SUB_B = prove
 (`!p q:real^(2,1)finite_sum. rh_pair_b (p - q) = rh_pair_b p - rh_pair_b q`,
  REWRITE_TAC[rh_pair_b; SNDCART_SUB; DROP_SUB]);;

let RH_PAIR_SMUL_SITE = prove
 (`!(r:real) (p:real^(2,1)finite_sum).
        rh_pair_site (r % p) = r % rh_pair_site p`,
  REWRITE_TAC[rh_pair_site; FSTCART_CMUL]);;

let RH_PAIR_SMUL_B = prove
 (`!(r:real) (p:real^(2,1)finite_sum). rh_pair_b (r % p) = r * rh_pair_b p`,
  REWRITE_TAC[rh_pair_b; SNDCART_CMUL; DROP_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* Affine evaluation.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_pair_eval = new_definition
 `rh_pair_eval (p:real^(2,1)finite_sum) (P:real^2) =
    rh_pair_site p dot P + rh_pair_b p`;;

let RH_PAIR_APPLY_DEF = prove
 (`!(p:real^(2,1)finite_sum) P.
        rh_pair_eval p P = rh_pair_site p dot P + rh_pair_b p`,
  REWRITE_TAC[rh_pair_eval]);;

let RH_PAIR_MK_APPLY = prove
 (`!(x:real^2) b P. rh_pair_eval (rh_pair_mk x b) P = x dot P + b`,
  REWRITE_TAC[rh_pair_eval; RH_PAIR_MK_PROJ]);;

let RH_PAIR_APPLY_ZERO = prove
 (`!p:real^(2,1)finite_sum. rh_pair_eval p (vec 0) = rh_pair_b p`,
  REWRITE_TAC[rh_pair_eval; DOT_RZERO; REAL_ADD_LID]);;

let RH_PAIR_ZERO_APPLY = prove
 (`!P:real^2. rh_pair_eval (vec 0) P = &0`,
  REWRITE_TAC[rh_pair_eval; RH_PAIR_ZERO_SITE; RH_PAIR_ZERO_B;
              DOT_LZERO; REAL_ADD_LID]);;

let RH_PAIR_ADD_APPLY = prove
 (`!(p:real^(2,1)finite_sum) q P.
        rh_pair_eval (p + q) P = rh_pair_eval p P + rh_pair_eval q P`,
  REWRITE_TAC[rh_pair_eval; RH_PAIR_ADD_SITE; RH_PAIR_ADD_B; DOT_LADD] THEN
  REAL_ARITH_TAC);;

let RH_PAIR_NEG_APPLY = prove
 (`!(p:real^(2,1)finite_sum) P. rh_pair_eval (--p) P = --(rh_pair_eval p P)`,
  REWRITE_TAC[rh_pair_eval; RH_PAIR_NEG_SITE; RH_PAIR_NEG_B; DOT_LNEG] THEN
  REAL_ARITH_TAC);;

let RH_PAIR_SUB_APPLY = prove
 (`!(p:real^(2,1)finite_sum) q P.
        rh_pair_eval (p - q) P = rh_pair_eval p P - rh_pair_eval q P`,
  REWRITE_TAC[rh_pair_eval; RH_PAIR_SUB_SITE; RH_PAIR_SUB_B; DOT_LSUB] THEN
  REAL_ARITH_TAC);;

let RH_PAIR_SMUL_APPLY = prove
 (`!(r:real) (p:real^(2,1)finite_sum) P.
        rh_pair_eval (r % p) P = r * rh_pair_eval p P`,
  REWRITE_TAC[rh_pair_eval; RH_PAIR_SMUL_SITE; RH_PAIR_SMUL_B; DOT_LMUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Rescaling and the Lipschitz bound.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_pair_rescale = new_definition
 `rh_pair_rescale (p:real^(2,1)finite_sum) (t:real) =
    rh_pair_mk (rh_pair_site p) (rh_pair_b p / t)`;;

let RH_PAIR_RESCALE_APPLY = prove
 (`!(p:real^(2,1)finite_sum) t (P:real^2).
        ~(t = &0)
        ==> rh_pair_eval (rh_pair_rescale p t) P = rh_pair_eval p (t % P) / t`,
  SIMP_TAC[rh_pair_eval; rh_pair_rescale; RH_PAIR_MK_PROJ; DOT_RMUL] THEN
  CONV_TAC REAL_FIELD);;

let RH_PAIR_RESCALE_ONE = prove
 (`!p:real^(2,1)finite_sum. rh_pair_rescale p (&1) = p`,
  REWRITE_TAC[rh_pair_rescale; REAL_DIV_1; RH_PAIR_MK_PROJ]);;

let RH_PAIR_RESCALE_RESCALE = prove
 (`!(p:real^(2,1)finite_sum) s t.
        rh_pair_rescale (rh_pair_rescale p s) t = rh_pair_rescale p (s * t)`,
  REWRITE_TAC[rh_pair_rescale; RH_PAIR_MK_PROJ; real_div; REAL_INV_MUL;
              REAL_MUL_ASSOC]);;

let RH_PAIR_LIPSCHITZ = prove
 (`!(p:real^(2,1)finite_sum) (x:real^2) y.
        abs(rh_pair_eval p x - rh_pair_eval p y) <=
        norm(rh_pair_site p) * norm(x - y)`,
  ASM_SMT_TAC[rh_pair_eval; DOT_RSUB; NORM_CAUCHY_SCHWARZ_ABS]);;

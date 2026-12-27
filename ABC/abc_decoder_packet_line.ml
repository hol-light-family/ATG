(* ========================================================================= *)
(* Interpolation on an elementary line (paper, section 7.2). The orbit       *)
(* supplies a polynomial path anchored at a chosen integer t on the line,    *)
(* with Carnot degree control and changes of increment controlled in small   *)
(* weight; extracting an increment coefficient gives a polynomial section    *)
(* whose Taylor coefficients lie in enlarged packets, and lowering by a      *)
(* power of Frobenius (ABC/abc_decoder_packet_cartier.ml) brings its degree  *)
(* down to 4 s^2 q (ABC_DECODER_ORBIT_PACKET_SPAN_INTERPOLATE).              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_decoder_packet_construct.ml (packets as sets of    *)
(*   vectors on the ambient set) and ABC/abc_decoder_packet_strong.ml        *)
(*   (univariate polynomials in poly_ring (integer_mod_ring p) (:1), their   *)
(*   membership being part of the conclusion; poly_deg, poly_eval,           *)
(*   poly_taylor_shift; integer casts ring_of_int). The real sigma is sg;    *)
(*   the points of the line are the group products of g with                 *)
(*   abc_decoder_simple integer_ring s i t. There is no hypothesis on a and  *)
(*   sg.                                                                     *)
(* - The typing is explicit: the orbit, g in the group, i < s; the vector z  *)
(*   lies in the packet, hence in rvector over the ambient set.              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_packet_construct.ml";;
needs "ABC/abc_decoder_packet_cartier.ml";;
needs "ABC/abc_decoder_parameter.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas. Substitution and coefficient extraction, the generators           *)
(* (ABC_DECODER_LINE_GEN), and closure of the interpolation property under   *)
(* the module operations (ABC_DECODER_LINE_INTERP_SMUL, _INTERP_ADD,         *)
(* _INTERP_SUBMODULE).                                                       *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_LINE_EXTEND_SUBRING = prove
 (`!(r:A ring) (S:V->bool) (tw:W->bool) x p.
        (!i. i IN S ==> x i IN ring_carrier(poly_ring r tw)) /\
        p IN ring_carrier(poly_ring r S)
        ==> poly_extend (r,poly_ring r (:W)) (poly_const r) x p IN
            ring_carrier(poly_ring r tw)`,
  MATCH_ACCEPT_TAC ABC_DECODER_TRANSFER_EXTEND_SUBRING);;

let ABC_DECODER_LINE_EXTEND_COMPOSE = prove
 (`!(r:A ring) (S:X->bool) (z:X->(Y->num)->A)
    (e:((Y->num)->A)->(W->num)->A) p.
        ring_homomorphism (poly_ring r (:Y),poly_ring r (:W)) e /\
        (!c. c IN ring_carrier r ==> e (poly_const r c) = poly_const r c) /\
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:Y))) /\
        p IN ring_carrier(poly_ring r S)
        ==> e (poly_extend (r,poly_ring r (:Y)) (poly_const r) z p) =
            poly_extend (r,poly_ring r (:W)) (poly_const r) (\i. e (z i)) p`,
  MATCH_ACCEPT_TAC ABC_DECODER_PARAMETER_EXTEND_COMPOSE_GEN);;

let ABC_DECODER_LINE_MONO_IN = prove
 (`!p s q v.
        v IN abc_decoder_ambient p s q
        ==> tr_mv_polynomial_monomial (integer_mod_ring p) v
              (ring_1 (integer_mod_ring p)) IN
            ring_carrier(poly_ring (integer_mod_ring p) (abc_decoder_slot s))`,
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1;
    ABC_DECODER_AMBIENT_VARS; FINITE_SUBSET; FINITE_ABC_DECODER_SLOT]);;

let ABC_DECODER_LINE_PATH = prove
 (`!p s point g i t.
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s
        ==> ?path:(num#num)#num->(((num#num)#num)option->num)->int.
            (!v. v IN abc_decoder_slot s
                 ==> path v IN
                     ring_carrier(poly_ring (integer_mod_ring p)
                       (NONE INSERT IMAGE SOME (abc_decoder_slot s)))) /\
            (!v. v IN abc_decoder_slot s
                 ==> abc_witt_deg (integer_mod_ring p)
                       (abc_decoder_option_elim (&1) (abc_decoder_carnot p))
                       (abc_decoder_carnot p v) (path v)) /\
            (!v. v IN abc_decoder_slot s
                 ==> poly_extend (integer_mod_ring p,
                         poly_ring (integer_mod_ring p) (:(num#num)#num))
                       (poly_const (integer_mod_ring p))
                       (abc_decoder_option_elim
                          (poly_const (integer_mod_ring p)
                             (ring_of_int (integer_mod_ring p) t))
                          (poly_var (integer_mod_ring p)))
                       (path v) =
                     point (group_mul(abc_decoder_g s integer_ring) g
                              (abc_decoder_simple integer_ring s i t)) v) /\
            (!x. ?change:(num#num)#num->(((num#num)#num)option->num)->int.
                   (!v. v IN abc_decoder_slot s
                        ==> change v IN ring_carrier(poly_ring
                              (integer_mod_ring p)
                              (NONE INSERT IMAGE SOME (abc_decoder_slot s)))) /\
                   (!v. v IN abc_decoder_slot s
                        ==> abc_witt_low (integer_mod_ring p)
                              (abc_decoder_option_elim (&1)
                                 (abc_decoder_small_wt p))
                              (abc_decoder_small_wt p v) (change v)) /\
                   (!v. v IN abc_decoder_slot s
                        ==> poly_extend (integer_mod_ring p,
                              poly_ring (integer_mod_ring p)
                                        (:((num#num)#num)option))
                              (poly_const (integer_mod_ring p))
                              (abc_decoder_option_elim
                                 (poly_add (integer_mod_ring p)
                                    (poly_const (integer_mod_ring p)
                                       (ring_of_int (integer_mod_ring p) x))
                                    (poly_var (integer_mod_ring p) NONE))
                                 (\u. poly_var (integer_mod_ring p) (SOME u)))
                              (path v) =
                            poly_extend (integer_mod_ring p,
                              poly_ring (integer_mod_ring p)
                                        (:((num#num)#num)option))
                              (poly_const (integer_mod_ring p)) change
                              (point (group_mul(abc_decoder_g s integer_ring) g
                                        (abc_decoder_simple integer_ring s i x))
                                     v)))`,
  ASM_SMT_TAC[abc_decoder_orbit]);;

let ABC_DECODER_LINE_EXPAND = prove
 (`!(r:A ring) (h:(X->num)->A) N.
        ring_polynomial r h /\ FINITE N /\
        (!n. n IN N ==> FINITE(monomial_vars n)) /\
        {n | ~(h n = ring_0 r)} SUBSET N
        ==> h = ring_sum (poly_ring r (:X)) N
                  (\n. tr_mv_polynomial_monomial r n (h n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m. (h:(X->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:X->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r N (\n. if n = m then (h:(X->num)->A) m else ring_0 r)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_SUM_EQ]]);;

let ABC_DECODER_LINE_COEFF_IN = prove
 (`!(s:W->bool) (r:A ring) p m.
        p IN ring_carrier(poly_ring r s) ==> p m IN ring_carrier r`,
  MATCH_ACCEPT_TAC POLY_MONOMIAL_IN_CARRIER);;

let ABC_DECODER_LINE_COMBINE = prove
 (`!(r:A ring) (V:K->bool) (H:K->(X->num)->A)
    (e:((X->num)->A)->(W->num)->A) mm B.
        FINITE V /\
        (!v. v IN V ==> ring_polynomial r (H v)) /\
        ring_homomorphism (poly_ring r (:X),poly_ring r (:W)) e /\
        (!c. c IN ring_carrier r ==> e (poly_const r c) = poly_const r c) /\
        submodule r (free_module r V) B /\
        (!n. (?v. v IN V /\ ~(H v n = ring_0 r)) /\
             ~(e (tr_mv_polynomial_monomial r n (ring_1 r)) mm = ring_0 r)
             ==> RESTRICTION V (\v. H v n) IN B)
        ==> RESTRICTION V (\v. e (H v) mm) IN B`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "bhyp") THEN
  SUBGOAL_THEN `!v n. v IN V ==> (H:K->(X->num)->A) v n IN ring_carrier r`
  (LABEL_TAC "hcar") THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  ABBREV_TAC `N = UNIONS {{n | ~((H:K->(X->num)->A) v n = ring_0 r)} | v IN
      V}` THEN
  SUBGOAL_THEN
   `!n. n IN (N:(X->num)->bool) <=> ?v. v IN V /\ ~((H:K->(X->num)->A) v n =
       ring_0 r)`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (N:(X->num)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_polynomial]) THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n IN (N:(X->num)->bool) ==> FINITE(monomial_vars n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_polynomial; ring_powerseries; INFINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN V ==> {n | ~((H:K->(X->num)->A) v n = ring_0 r)} SUBSET N`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. FINITE(monomial_vars n)
        ==> (e:((X->num)->A)->(W->num)->A)
              (tr_mv_polynomial_monomial r n (ring_1 r)) IN
            ring_carrier(poly_ring r (:W))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
      TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c n. c IN ring_carrier r /\ FINITE(monomial_vars n)
          ==> (e:((X->num)->A)->(W->num)->A) (tr_mv_polynomial_monomial r n c) =
              poly_mul r (poly_const r c)
                (e (tr_mv_polynomial_monomial r n (ring_1 r)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `tr_mv_polynomial_monomial r n c =
      poly_mul r (poly_const r c)
        (tr_mv_polynomial_monomial r (n:X->num) (ring_1 (r:A ring)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:X->num` THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        (ISPEC `(:X)` (SPEC `r:A ring` TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY)) o
        rand o snd) THEN
      ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1;
        TR_MV_POLYNOMIAL_COEFF_MONOMIAL_APPLY; RING_MUL_RID; RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(SPECL [`poly_const r c:(X->num)->A`;
                  `tr_mv_polynomial_monomial r (n:X->num) (ring_1 (r:A ring))`]
      (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
        `ring_homomorphism (poly_ring r (:X),poly_ring r (:W))
           (e:((X->num)->A)->(W->num)->A)`))) THEN
    ASM_SMT_TAC[POLY_CONST; TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1;
      POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN V
        ==> (e:((X->num)->A)->(W->num)->A) ((H:K->(X->num)->A) v) mm =
            ring_sum r N
              (\n. ring_mul r (H v n)
                     (e (tr_mv_polynomial_monomial r n (ring_1 r)) mm))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(H:K->(X->num)->A) v`; `N:(X->num)->bool`]
      ABC_DECODER_LINE_EXPAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
    MP_TAC(ISPECL
     [`\n. tr_mv_polynomial_monomial r n ((H:K->(X->num)->A) v n)`;
      `N:(X->num)->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
        `ring_homomorphism (poly_ring r (:X),poly_ring r (:W))
           (e:((X->num)->A)->(W->num)->A)`))) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_MV_POLYNOMIAL_COEFF_SUM_APPLY o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_IN_CARRIER;
        TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RING_SUM_EQ; o_THM; TR_MV_POLYNOMIAL_COEFF_C_MUL_APPLY];
    ALL_TAC] THEN
  ABBREV_TAC
   `yv = \n:X->num.
          if (e:((X->num)->A)->(W->num)->A)
               (tr_mv_polynomial_monomial r n (ring_1 r)) mm = ring_0 r
          then group_id (FST(free_module r (V:K->bool)))
          else RESTRICTION V (\v. (H:K->(X->num)->A) v n)` THEN
  SUBGOAL_THEN
   `RESTRICTION V (\v. (e:((X->num)->A)->(W->num)->A)
                          ((H:K->(X->num)->A) v) mm) =
    RESTRICTION V
      (\v. ring_sum r N
             (\n. ring_mul r
                    (e (tr_mv_polynomial_monomial r n (ring_1 r)) mm)
                    ((yv:(X->num)->K->A) n v)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `v:K` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `n:X->num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    EXPAND_TAC "yv" THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[FREE_MODULE; RESTRICTION] THENL
     [ASM_SMT_TAC[RING_MUL_RZERO; RING_0];
      ASM_SMT_TAC[RING_MUL_SYM; ABC_DECODER_LINE_COEFF_IN]];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_CONSTRUCT_COMBINATION THEN
  ASM_SMT_TAC[ABC_DECODER_LINE_COEFF_IN; ABC_DECODER_CONSTRUCT_SUBMODULE_ID]);;

let ABC_DECODER_LINE_SUBST_DEG = prove
 (`!(r:A ring) (S:X->bool) (z:X->(Y->num)->A) (w:X->real) (v:Y->real) d f.
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:Y))) /\
        (!i. i IN S ==> abc_witt_deg r v (w i) (z i)) /\
        f IN ring_carrier(poly_ring r S) /\ abc_witt_deg r w d f
        ==> abc_witt_deg r v d
              (poly_extend (r,poly_ring r (:Y)) (poly_const r) z f)`,
  MATCH_ACCEPT_TAC ABC_DECODER_OPTION_SUBST_DEG);;

let ABC_DECODER_LINE_SUBST_LOW = prove
 (`!(r:A ring) (S:X->bool) (z:X->(Y->num)->A) (w:X->real) (v:Y->real) d f.
        (!i. i IN S ==> z i IN ring_carrier(poly_ring r (:Y))) /\
        (!i. i IN S ==> abc_witt_low r v (w i) (z i)) /\
        f IN ring_carrier(poly_ring r S) /\ abc_witt_low r w d f
        ==> abc_witt_low r v d
              (poly_extend (r,poly_ring r (:Y)) (poly_const r) z f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_extend (r,poly_ring r (:Y)) (poly_const r) z f =
    poly_extend (r,poly_ring r (:Y)) (poly_const r)
      (\i. if i IN S then (z:X->(Y->num)->A) i else poly_0 r) f`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[POLY_EXTEND_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_0;
    ABC_WITT_LOW_SUBST; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; POLY_EXTEND_CONST; POLY_EXTEND_VAR;
    ABC_WITT_LOW_C; POLY_RING_IMP_POLYNOMIAL; ABC_WITT_LOW_ZERO]);;

let ABC_DECODER_LINE_COEFF_VARS = prove
 (`!(r:A ring) (s:V->bool) f n.
        f IN ring_carrier(poly_ring r s) /\ ~(f n = ring_0 r)
        ==> monomial_vars n SUBSET s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[poly_vars; IN_UNIONS]);;

let ABC_DECODER_LINE_MONO_SLOT = prove
 (`!p s n.
        monomial_vars n SUBSET abc_decoder_slot s
        ==> tr_mv_polynomial_monomial (integer_mod_ring p) n
              (ring_1 (integer_mod_ring p)) IN
            ring_carrier(poly_ring (integer_mod_ring p) (abc_decoder_slot s))`,
  ASM_SMT_TAC[TR_MV_POLYNOMIAL_MONOMIAL_IN_POLY_RING; RING_1; FINITE_SUBSET;
    FINITE_ABC_DECODER_SLOT]);;

let ABC_DECODER_LINE_GEN = prove
 (`!p s point q a sg g i t m.
   abc_decoder_orbit p s point /\
   g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s /\
   m IN abc_decoder_aperture p s q a
   ==> ?w:((num#num)#num->num)->(1->num)->int.
        (!v. v IN abc_decoder_ambient p s q
             ==> w v IN ring_carrier(poly_ring (integer_mod_ring p) (:1))) /\
        (!v. v IN abc_decoder_ambient p s q
             ==> poly_deg (integer_mod_ring p) (w v) <= 4 * s EXP 2 * q) /\
        (!v. v IN abc_decoder_ambient p s q
             ==> poly_eval (integer_mod_ring p) (w v)
                   (ring_of_int (integer_mod_ring p) t) =
                 abc_decoder_orbit_gen p s point q
                   (group_mul(abc_decoder_g s integer_ring) g
                      (abc_decoder_simple integer_ring s i t)) m v) /\
        (!x h. &h + &1 <= sg * &q
               ==> RESTRICTION (abc_decoder_ambient p s q)
                     (\v. poly_taylor_shift (integer_mod_ring p)
                            (ring_of_int (integer_mod_ring p) x)
                            (w v) (\u:1. h)) IN
                   abc_decoder_orbit_packet_span p s point q (a + sg)
                     (group_mul(abc_decoder_g s integer_ring) g
                        (abc_decoder_simple integer_ring s i x)))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  MP_TAC(SPEC_ALL ABC_DECODER_LINE_PATH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `pth:(num#num)#num->(((num#num)#num)option->num)->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "pin") (CONJUNCTS_THEN2 (LABEL_TAC "pdeg")
      (CONJUNCTS_THEN2 (LABEL_TAC "peval") (LABEL_TAC "pchg")))))) THEN
  (ABBREV_TAC
   `fv = \v:(num#num)#num->num.
          poly_extend (integer_mod_ring p,
                       poly_ring (integer_mod_ring p) (:((num#num)#num)option))
            (poly_const (integer_mod_ring p))
            (pth:(num#num)#num->(((num#num)#num)option->num)->int)
            (tr_mv_polynomial_monomial (integer_mod_ring p) v
               (ring_1 (integer_mod_ring p)))`) THEN
  (SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> (fv:((num#num)#num->num)->(((num#num)#num)option->num)->int) v IN
            ring_carrier(poly_ring (integer_mod_ring p)
              (NONE INSERT IMAGE SOME (abc_decoder_slot s)))`
  (LABEL_TAC "fin") THENL
   [ASM_SMT_TAC[ABC_DECODER_LINE_EXTEND_SUBRING; ABC_DECODER_LINE_MONO_IN];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> ring_polynomial (integer_mod_ring p)
              ((fv:((num#num)#num->num)->(((num#num)#num)option->num)->int) v)`
  (LABEL_TAC "fpoly") THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> abc_decoder_option_equiv_right
              ((fv:((num#num)#num->num)->(((num#num)#num)option->num)->int) v)
              (m:(num#num)#num->num) IN
            ring_carrier(poly_ring (integer_mod_ring p) (:1))`
  (LABEL_TAC "oerin") THENL
   [ASM_SMT_TAC[ABC_DECODER_LINE_COEFF_IN; RING_HOMOMORPHISM_IN_CARRIER;
      ABC_DECODER_OPTION_EQUIV_RIGHT_HOM; ABC_DECODER_OPTION_IN_POLY_UNIV];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> abc_witt_deg (integer_mod_ring p)
              (abc_decoder_option_elim (&1) (abc_decoder_carnot p))
              (abc_witt_weight (abc_decoder_carnot p) v)
              ((fv:((num#num)#num->num)->(((num#num)#num)option->num)->int) v)`
  (LABEL_TAC "fdeg") THENL
   [X_GEN_TAC `v:(num#num)#num->num` THEN DISCH_TAC THEN EXPAND_TAC "fv" THEN
    MATCH_MP_TAC ABC_DECODER_LINE_SUBST_DEG THEN
    MAP_EVERY EXISTS_TAC [`abc_decoder_slot s`; `abc_decoder_carnot p`] THEN
    ASM_SMT_TAC[ABC_DECODER_LINE_MONO_IN; ABC_DECODER_OPTION_IN_POLY_UNIV;
      POLY_RING_IMP_POLYNOMIAL; ABC_WITT_DEG_MONOMIAL];
    ALL_TAC]) THEN
  (EXISTS_TAC
   `\v. abc_decoder_cartier_lower (integer_mod_ring p) (p EXP (s - 1))
          (ring_of_int (integer_mod_ring p) t)
          (abc_decoder_option_equiv_right
             ((fv:((num#num)#num->num)->(((num#num)#num)option->num)->int) v)
             (m:(num#num)#num->num))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
  [(REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_DECODER_CARTIER_LOWER_IN_CARRIER THEN
  ASM_SIMP_TAC[RING_OF_INT]);
   (X_GEN_TAC `v:(num#num)#num->num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_DECODER_CARTIER_NAT_DEGREE_LOWER_LE THEN
  ASM_SIMP_TAC[RING_OF_INT; EXP_LT_0; PRIME_IMP_NZ] THEN
  MATCH_MP_TAC ABC_DECODER_OPTION_DEGREE_COARSE THEN
  MAP_EVERY EXISTS_TAC [`abc_decoder_slot s`; `abc_decoder_carnot p`] THEN
  ASM_SIMP_TAC[ABC_DECODER_CARNOT_NONNEG] THEN
  MATCH_MP_TAC ABC_WITT_DEG_MONO THEN
  EXISTS_TAC `abc_witt_weight (abc_decoder_carnot p) v` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(v:(num#num)#num->num) IN abc_decoder_ambient p s q` THEN
  REWRITE_TAC[abc_decoder_ambient; IN_ELIM_THM; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  REAL_ARITH_TAC);
   (X_GEN_TAC `v:(num#num)#num->num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_DECODER_CARTIER_EVAL_LOWER; INTEGER_MOD_RING_CHAR;
    ABC_DECODER_OPTION_EQUIV_RIGHT_EVAL_COEFF; RING_OF_INT] THEN
  EXPAND_TAC "fv" THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `abc_decoder_slot s`;
    `pth:(num#num)#num->(((num#num)#num)option->num)->int`;
    `poly_const (integer_mod_ring p)
       (ring_of_int (integer_mod_ring p) t):((num#num)#num->num)->int`;
    `tr_mv_polynomial_monomial (integer_mod_ring p) (v:(num#num)#num->num)
       (ring_1 (integer_mod_ring p))`] ABC_DECODER_PARAMETER_EVAL_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_CONST; RING_OF_INT; ABC_DECODER_LINE_MONO_IN;
      ABC_DECODER_OPTION_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[abc_decoder_orbit_gen; RESTRICTION] THEN
  AP_THM_TAC THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `abc_decoder_slot s` THEN
  ASM_SIMP_TAC[ABC_DECODER_LINE_MONO_IN] THEN
  ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL;
    ABC_DECODER_ORBIT_POINT_IN; GROUP_MUL; ABC_DECODER_SIMPLE_IN;
    INTEGER_RING]);
   (REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_DECODER_CARTIER_TAYLOR_COEFF_LOWER_MEM THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CHAR; FINITE_ABC_DECODER_AMBIENT; RING_OF_INT;
               ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC) THEN
   (USE_THEN "pchg" (MP_TAC o SPEC `x:int`) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `chg:(num#num)#num->(((num#num)#num)option->num)->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "cin")
      (CONJUNCTS_THEN2 (LABEL_TAC "clow") (LABEL_TAC "crel"))))) THEN
   (SUBGOAL_THEN
   `group_mul(abc_decoder_g s integer_ring) g
      (abc_decoder_simple integer_ring s i x)
    IN group_carrier(abc_decoder_g s integer_ring)` (LABEL_TAC "gxin") THENL
   [ASM_SMT_TAC[GROUP_MUL; ABC_DECODER_SIMPLE_IN; INTEGER_RING];
     ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN abc_decoder_slot s
        ==> point (group_mul(abc_decoder_g s integer_ring) g
                     (abc_decoder_simple integer_ring s i x)) u IN
            ring_carrier(poly_ring (integer_mod_ring p) (abc_decoder_slot s))`
   (LABEL_TAC "ptin") THENL
   [ASM_SMT_TAC[ABC_DECODER_ORBIT_POINT_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. (if u IN abc_decoder_slot s then
           (chg:(num#num)#num->(((num#num)#num)option->num)->int) u
         else poly_0 (integer_mod_ring p)) IN
        ring_carrier(poly_ring (integer_mod_ring p) (:((num#num)#num)option))`
   (LABEL_TAC "cuin") THENL
   [ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_0;
      POLY_RING_IMP_POLYNOMIAL]; ALL_TAC] THEN
  ABBREV_TAC
   `ec = poly_extend (integer_mod_ring p,
                   poly_ring (integer_mod_ring p) (:((num#num)#num)option))
        (poly_const (integer_mod_ring p))
        (\u. if u IN abc_decoder_slot s then
               (chg:(num#num)#num->(((num#num)#num)option->num)->int) u
             else poly_0 (integer_mod_ring p))` THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring (integer_mod_ring p) (:(num#num)#num),
      poly_ring (integer_mod_ring p) (:((num#num)#num)option)) ec /\
    (!c. c IN ring_carrier(integer_mod_ring p)
         ==> ec (poly_const (integer_mod_ring p) c) =
             poly_const (integer_mod_ring p) c)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ehom") (LABEL_TAC "econst")) THENL
   [EXPAND_TAC "ec" THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; POLY_EXTEND_CONST;
      RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC]) THEN
   (SUBGOAL_THEN
   `RESTRICTION (abc_decoder_ambient p s q)
     (\v. poly_taylor_shift (integer_mod_ring p)
            (ring_of_int (integer_mod_ring p) x)
            (abc_decoder_option_equiv_right
               ((fv:((num#num)#num->num)->(((num#num)#num)option->num)->int) v)
               m)
            (\u:1. d)) =
    RESTRICTION (abc_decoder_ambient p s q)
     (\v. (ec:(((num#num)#num->num)->int)->(((num#num)#num)option->num)->int)
            (poly_extend (integer_mod_ring p,
                          poly_ring (integer_mod_ring p) (:(num#num)#num))
               (poly_const (integer_mod_ring p))
               (point (group_mul(abc_decoder_g s integer_ring) g
                         (abc_decoder_simple integer_ring s i x)))
               (tr_mv_polynomial_monomial (integer_mod_ring p) v
                  (ring_1 (integer_mod_ring p))))
            (abc_decoder_option_elim d m))`
   SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `v:(num#num)#num->num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_DECODER_OPTION_EQUIV_RIGHT_TAYLOR_COEFF; RING_OF_INT;
      ABC_DECODER_OPTION_EQUIV_RIGHT_COEFF_COEFF] THEN
    AP_THM_TAC THEN EXPAND_TAC "fv" THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `abc_decoder_slot s`;
      `pth:(num#num)#num->(((num#num)#num)option->num)->int`;
      `poly_extend (integer_mod_ring p,
                    poly_ring (integer_mod_ring p) (:((num#num)#num)option))
         (poly_const (integer_mod_ring p))
         (abc_decoder_option_elim
            (poly_add (integer_mod_ring p)
               (poly_const (integer_mod_ring p)
                  (ring_of_int (integer_mod_ring p) x))
               (poly_var (integer_mod_ring p) NONE))
            (\j. poly_var (integer_mod_ring p) (SOME j)))`;
      `tr_mv_polynomial_monomial (integer_mod_ring p) (v:(num#num)#num->num)
         (ring_1 (integer_mod_ring p))`] ABC_DECODER_LINE_EXTEND_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_DECODER_LINE_MONO_IN] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
        REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV] THEN
        MATCH_MP_TAC option_INDUCT THEN
        ASM_SMT_TAC[abc_decoder_option_elim; ABC_DECODER_OPTION_IN_POLY_UNIV;
          RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
          RING_OF_INT];
        ASM_SMT_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST];
        ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `abc_decoder_slot s`;
      `point (group_mul(abc_decoder_g s integer_ring) g
                (abc_decoder_simple integer_ring s i x)):
       (num#num)#num->((num#num)#num->num)->int`;
      `ec:(((num#num)#num->num)->int)->(((num#num)#num)option->num)->int`;
      `tr_mv_polynomial_monomial (integer_mod_ring p) (v:(num#num)#num->num)
         (ring_1 (integer_mod_ring p))`] ABC_DECODER_LINE_EXTEND_COMPOSE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; POLY_RING_IMP_POLYNOMIAL;
        ABC_DECODER_LINE_MONO_IN];
      DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "ec" THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
    ASM_SMT_TAC[POLY_EXTEND; POLY_EXTEND_EQ; ABC_DECODER_LINE_MONO_IN];
    ALL_TAC]) THEN
   (SUBGOAL_THEN
   `!v. v IN abc_decoder_ambient p s q
        ==> poly_extend (integer_mod_ring p,
                         poly_ring (integer_mod_ring p) (:(num#num)#num))
              (poly_const (integer_mod_ring p))
              (point (group_mul(abc_decoder_g s integer_ring) g
                        (abc_decoder_simple integer_ring s i x)))
              (tr_mv_polynomial_monomial (integer_mod_ring p) v
                 (ring_1 (integer_mod_ring p))) IN
            ring_carrier(poly_ring (integer_mod_ring p) (abc_decoder_slot s))`
   (LABEL_TAC "hin") THENL
   [ASM_SMT_TAC[ABC_DECODER_LINE_EXTEND_SUBRING; ABC_DECODER_LINE_MONO_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_DECODER_LINE_COMBINE THEN
  EXISTS_TAC `integer_mod_ring p` THEN
  ASM_SIMP_TAC[FINITE_ABC_DECODER_AMBIENT;
               ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
    ALL_TAC] THEN
  X_GEN_TAC `n:(num#num)#num->num` THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `v0:(num#num)#num->num` STRIP_ASSUME_TAC)
    (LABEL_TAC "nz"))) THEN
   (SUBGOAL_THEN `monomial_vars (n:(num#num)#num->num) SUBSET abc_decoder_slot
       s`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_LINE_COEFF_VARS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[abc_decoder_orbit_gen] ABC_DECODER_ORBIT_GEN_MEM)
    THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `monomial_vars (m:(num#num)#num->num) SUBSET abc_decoder_slot s /\
    abc_witt_weight (abc_decoder_small_wt p) m <= a * &q * &p pow (s - 1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:(num#num)#num->num) IN abc_decoder_aperture p s q a` THEN
    REWRITE_TAC[abc_decoder_aperture; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_witt_weight (abc_decoder_small_wt p) n <=
    &d + abc_witt_weight (abc_decoder_small_wt p) m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`abc_decoder_small_wt p`; `m:(num#num)#num->num`; `d:num`]
      ABC_DECODER_WEIGHT_OPTION) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; FINITE_ABC_DECODER_SLOT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    REMOVE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ABC_WITT_LOW_COEFF_EQ_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`abc_decoder_option_elim (&1) (abc_decoder_small_wt p)`;
      `abc_witt_weight (abc_decoder_small_wt p) n`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ec" THEN
    MATCH_MP_TAC ABC_DECODER_LINE_SUBST_LOW THEN
    MAP_EVERY EXISTS_TAC [`abc_decoder_slot s`; `abc_decoder_small_wt p`] THEN
    ASM_SMT_TAC[ABC_DECODER_LINE_MONO_SLOT; ABC_WITT_LOW_MONOMIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!wn d wm a sg q pp hh.
      wn <= d + wm /\ wm <= a * q * pp /\ d < hh * pp /\
      hh * pp <= (sg * q) * pp
      ==> wn <= (a + sg) * q * pp`) THEN
  MAP_EVERY EXISTS_TAC
   [`&d`; `abc_witt_weight (abc_decoder_small_wt p) m`; `&h + &1`] THEN
  ASM_SIMP_TAC[REAL_LE_RMUL; REAL_POS; REAL_OF_NUM_LT;
    REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_ADD])]);;

let ABC_DECODER_LINE_TAYLOR_ADD = prove
 (`!(r:A ring) a f g n.
        a IN ring_carrier r /\
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_add r f g) n =
            ring_add r (poly_taylor_shift r a f n) (poly_taylor_shift r a g n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`f:(1->num)->A`;
      `g:(1->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SMT_TAC[POLY_RING_CLAUSES; poly_add]);;

let ABC_DECODER_LINE_TAYLOR_CMUL = prove
 (`!(r:A ring) a c f n.
        a IN ring_carrier r /\ c IN ring_carrier r /\
        f IN ring_carrier(poly_ring r (:1))
        ==> poly_taylor_shift r a (poly_mul r (poly_const r c) f) n =
            ring_mul r c (poly_taylor_shift r a f n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`poly_const r
      c:(1->num)->A`; `f:(1->num)->A`] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN ASM_SMT_TAC[POLY_TAYLOR_SHIFT_CONST;
    POLY_MUL_CONST; ABC_DECODER_OPTION_IN_POLY_UNIV;
    POLY_TAYLOR_SHIFT_IN_CARRIER]);;

let ABC_DECODER_LINE_TAYLOR_ZERO = prove
 (`!(r:A ring) a n.
        a IN ring_carrier r
        ==> poly_taylor_shift r a (poly_0 r) n = ring_0 r`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_TAYLOR_SHIFT; RING_HOMOMORPHISM_0;
    POLY_RING_CLAUSES; POLY_0]);;

let ABC_DECODER_LINE_FREE_INV_SMUL = prove
 (`!(r:A ring) (k:K->bool) x.
        x IN group_carrier(FST(free_module r k))
        ==> group_inv (FST(free_module r k)) x =
            SND(free_module r k) (ring_neg r (ring_1 r)) x`,
  ASM_SIMP_TAC[FREE_MODULE; IN_ELIM_THM; RESTRICTION_EXTENSION; RING_MUL_LNEG;
    RING_MUL_LID; RING_1]);;

let ABC_DECODER_LINE_INTERP_SMUL = prove
 (`!(r:A ring) (k:K->bool) D tt (Q:num->bool) (B:int->(K->A)->bool) c z w.
        tt IN ring_carrier r /\ c IN ring_carrier r /\
        (!x. submodule r (free_module r k) (B x)) /\
        (!v. v IN k ==> w v IN ring_carrier(poly_ring r (:1))) /\
        (!v. v IN k ==> poly_deg r (w v) <= D) /\
        (!v. v IN k ==> poly_eval r (w v) tt = z v) /\
        (!x h. Q h
               ==> RESTRICTION k
                     (\v. poly_taylor_shift r (ring_of_int r x) (w v) (\u:1. h))
                   IN B x)
        ==> (!v. v IN k
                 ==> poly_mul r (poly_const r c) (w v) IN
                     ring_carrier(poly_ring r (:1))) /\
            (!v. v IN k
                 ==> poly_deg r (poly_mul r (poly_const r c) (w v)) <= D) /\
            (!v. v IN k
                 ==> poly_eval r (poly_mul r (poly_const r c) (w v)) tt =
                     SND(free_module r k) c z v) /\
            (!x h. Q h
                   ==> RESTRICTION k
                         (\v. poly_taylor_shift r (ring_of_int r x)
                                (poly_mul r (poly_const r c) (w v)) (\u:1. h))
                       IN B x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v. v IN k ==> ring_polynomial r ((w:K->(1->num)->A) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_MUL;
     RING_POLYNOMIAL_CONST];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_DEG_CMUL_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[POLY_EVAL_MUL; POLY_EVAL_CONST; RING_POLYNOMIAL_CONST;
      FREE_MODULE; RESTRICTION];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION k
        (\v. poly_taylor_shift r (ring_of_int r x)
               (poly_mul r (poly_const r c) ((w:K->(1->num)->A) v)) (\u:1. h)) =
      SND(free_module r k) c
        (RESTRICTION k
          (\v. poly_taylor_shift r (ring_of_int r x) (w v) (\u:1. h)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FREE_MODULE; RESTRICTION_EXTENSION; RESTRICTION;
        ABC_DECODER_LINE_TAYLOR_CMUL; RING_OF_INT];
      ALL_TAC] THEN
    ASM_SMT_TAC[submodule]]);;

let ABC_DECODER_LINE_INTERP_ADD = prove
 (`!(r:A ring) (k:K->bool) D tt (Q:num->bool) (B:int->(K->A)->bool)
    z1 z2 w1 w2.
        tt IN ring_carrier r /\
        (!x. submodule r (free_module r k) (B x)) /\
        (!v. v IN k ==> w1 v IN ring_carrier(poly_ring r (:1))) /\
        (!v. v IN k ==> poly_deg r (w1 v) <= D) /\
        (!v. v IN k ==> poly_eval r (w1 v) tt = z1 v) /\
        (!x h. Q h
               ==> RESTRICTION k
                     (\v. poly_taylor_shift r (ring_of_int r x) (w1 v) (\u:1.
                         h))
                   IN B x) /\
        (!v. v IN k ==> w2 v IN ring_carrier(poly_ring r (:1))) /\
        (!v. v IN k ==> poly_deg r (w2 v) <= D) /\
        (!v. v IN k ==> poly_eval r (w2 v) tt = z2 v) /\
        (!x h. Q h
               ==> RESTRICTION k
                     (\v. poly_taylor_shift r (ring_of_int r x) (w2 v) (\u:1.
                         h))
                   IN B x)
        ==> (!v. v IN k
                 ==> poly_add r (w1 v) (w2 v) IN
                     ring_carrier(poly_ring r (:1))) /\
            (!v. v IN k ==> poly_deg r (poly_add r (w1 v) (w2 v)) <= D) /\
            (!v. v IN k
                 ==> poly_eval r (poly_add r (w1 v) (w2 v)) tt =
                     group_mul (FST(free_module r k)) z1 z2 v) /\
            (!x h. Q h
                   ==> RESTRICTION k
                         (\v. poly_taylor_shift r (ring_of_int r x)
                                (poly_add r (w1 v) (w2 v)) (\u:1. h))
                       IN B x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!v. v IN k ==> ring_polynomial r ((w1:K->(1->num)->A) v)) /\
    (!v. v IN k ==> ring_polynomial r ((w2:K->(1->num)->A) v))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_ADD];
    ASM_SMT_TAC[POLY_DEG_ADD_LE];
    ASM_SIMP_TAC[POLY_EVAL_ADD; FREE_MODULE; RESTRICTION];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION k
        (\v. poly_taylor_shift r (ring_of_int r x)
               (poly_add r ((w1:K->(1->num)->A) v) (w2 v)) (\u:1. h)) =
      group_mul (FST(free_module r k))
        (RESTRICTION k
          (\v. poly_taylor_shift r (ring_of_int r x) (w1 v) (\u:1. h)))
        (RESTRICTION k
          (\v. poly_taylor_shift r (ring_of_int r x) (w2 v) (\u:1. h)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FREE_MODULE; RESTRICTION_EXTENSION; RESTRICTION;
        ABC_DECODER_LINE_TAYLOR_ADD; RING_OF_INT];
      ALL_TAC] THEN
    ASM_SMT_TAC[submodule; subgroup_of]]);;

let ABC_DECODER_LINE_INTERP_SUBMODULE = prove
 (`!(r:A ring) (k:K->bool) D tt (Q:num->bool) (B:int->(K->A)->bool).
        tt IN ring_carrier r /\
        (!x. submodule r (free_module r k) (B x))
        ==> submodule r (free_module r k)
              {z | z IN group_carrier(FST(free_module r k)) /\
                   ?w. (!v. v IN k ==> w v IN ring_carrier(poly_ring r (:1))) /\
                       (!v. v IN k ==> poly_deg r (w v) <= D) /\
                       (!v. v IN k ==> poly_eval r (w v) tt = z v) /\
                       (!x h. Q h
                              ==> RESTRICTION k
                                    (\v. poly_taylor_shift r (ring_of_int r x)
                                           (w v) (\u:1. h)) IN B x)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    EXISTS_TAC `\v:K. poly_0 (r:A ring):(1->num)->A` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ABC_DECODER_OPTION_IN_POLY_UNIV; RING_POLYNOMIAL_0];
      REWRITE_TAC[POLY_DEG_0; LE_0];
      ASM_SIMP_TAC[POLY_EVAL_0; FREE_MODULE; RESTRICTION];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ABC_DECODER_LINE_TAYLOR_ZERO; RING_OF_INT;
        GSYM(CONJUNCT1(CONJUNCT2 FREE_MODULE));
        ABC_DECODER_CONSTRUCT_SUBMODULE_ID]];
    X_GEN_TAC `z:K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `w:K->(1->num)->A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[ABC_DECODER_LINE_FREE_INV_SMUL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL_GEN; MODULE_FREE_MODULE; RING_NEG; RING_1];
      ALL_TAC] THEN
    EXISTS_TAC
     `\v. poly_mul r (poly_const r (ring_neg r (ring_1 r)))
            ((w:K->(1->num)->A) v)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ABC_DECODER_LINE_INTERP_SMUL THEN
    ASM_SIMP_TAC[RING_NEG; RING_1];
    MAP_EVERY X_GEN_TAC [`z1:K->A`; `z2:K->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `w1:K->(1->num)->A` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `w2:K->(1->num)->A` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `\v. poly_add r ((w1:K->(1->num)->A) v) (w2 v)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ABC_DECODER_LINE_INTERP_ADD THEN
        ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A`; `z:K->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `w:K->(1->num)->A` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL_GEN; MODULE_FREE_MODULE];
      ALL_TAC] THEN
    EXISTS_TAC `\v. poly_mul r (poly_const r c) ((w:K->(1->num)->A) v)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ABC_DECODER_LINE_INTERP_SMUL THEN
        ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interpolation statement.                                              *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ORBIT_PACKET_SPAN_INTERPOLATE = prove
 (`!p s point q a sg g i t z.
        abc_decoder_orbit p s point /\
        g IN group_carrier(abc_decoder_g s integer_ring) /\ i < s /\
        z IN abc_decoder_orbit_packet_span p s point q a
               (group_mul(abc_decoder_g s integer_ring) g
                  (abc_decoder_simple integer_ring s i t))
        ==> ?w:((num#num)#num->num)->(1->num)->int.
              (!v. v IN abc_decoder_ambient p s q
                   ==> w v IN ring_carrier
                                (poly_ring (integer_mod_ring p) (:1))) /\
              (!v. v IN abc_decoder_ambient p s q
                   ==> poly_deg (integer_mod_ring p) (w v) <=
                       4 * s EXP 2 * q) /\
              (!v. v IN abc_decoder_ambient p s q
                   ==> poly_eval (integer_mod_ring p) (w v)
                         (ring_of_int (integer_mod_ring p) t) = z v) /\
              (!x h. &h + &1 <= sg * &q
                     ==> RESTRICTION (abc_decoder_ambient p s q)
                           (\v. poly_taylor_shift (integer_mod_ring p)
                                  (ring_of_int (integer_mod_ring p) x)
                                  (w v) (\u:1. h)) IN
                         abc_decoder_orbit_packet_span p s point q (a + sg)
                           (group_mul(abc_decoder_g s integer_ring) g
                              (abc_decoder_simple integer_ring s i x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_DECODER_ORBIT_IMP) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `abc_decoder_ambient p s q`;
     `4 * s EXP 2 * q`; `ring_of_int (integer_mod_ring p) t`;
     `\h. &h + &1 <= sg * &q`;
     `\x. abc_decoder_orbit_packet_span p s point q (a + sg)
            (group_mul(abc_decoder_g s integer_ring) g
               (abc_decoder_simple integer_ring s i x))`]
     ABC_DECODER_LINE_INTERP_SUBMODULE) THEN
  REWRITE_TAC[RING_OF_INT; ABC_DECODER_ORBIT_PACKET_SPAN_SUBMODULE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] MODULE_SPAN_MINIMAL_GEN)) THEN
  DISCH_THEN(MP_TAC o SPEC
    `IMAGE (abc_decoder_orbit_gen p s point q
              (group_mul(abc_decoder_g s integer_ring) g
                 (abc_decoder_simple integer_ring s i t)))
           (abc_decoder_aperture p s q a)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((num#num)#num->num)->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:(num#num)#num->num`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    ASM_SMT_TAC[ABC_DECODER_LINE_GEN];
    REWRITE_TAC[GSYM abc_decoder_orbit_packet_span; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

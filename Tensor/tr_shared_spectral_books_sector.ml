(* ========================================================================= *)
(* Busemann convex sectors.  In a geodesic metric space with the Busemann    *)
(* convexity of metric fractions, two constant-speed rays from a common      *)
(* point whose distance at radius r is c r span a sector map on the          *)
(* parameter triangle, and the distances in the bounded sector are given by  *)
(* one seminorm of the parameter differences.                                *)
(*                                                                           *)
(*   tr_shared_spectral_books_seminorm nrm       nrm:real^N->real is a       *)
(*                    seminorm (subadditive and absolutely homogeneous)      *)
(*   tr_shared_spectral_books_is_segment m g x y   g is a constant-speed     *)
(*                    segment from x to y on [0,1] in the metric space m     *)
(*   tr_shared_spectral_books_is_geodesic m        any two points are joined *)
(*   tr_shared_spectral_books_sector_fraction m a b z t   z is at parameter  *)
(*                    t between a and b, metrically                          *)
(*   tr_shared_spectral_books_sector_busemann m   Busemann convexity in      *)
(*                    metric-fraction form                                   *)
(*   tr_shared_spectral_books_sector_segment m a b   a chosen segment        *)
(*   tr_shared_spectral_books_sector_domain d     the points p of the plane  *)
(*                    with p$1, p$2 nonnegative and p$1 + p$2 in d           *)
(*   tr_shared_spectral_books_sector_map m a b p   the sector map            *)
(*                                                                           *)
(* Main results: TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT,                    *)
(* _SECTOR_SEGMENT_FRACTION, _SECTOR_BUSEMANN_FRACTION_UNIQUE,               *)
(* _SECTOR_MAP_AXES, _SECTOR_DOMAIN_ICC_INTERIOR_NONEMPTY and                *)
(* _SECTOR_MAP_TRIANGLE_SEMINORM.                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - A metric space is a metric m:A metric (Multivariate/metric.ml); its    *)
(*    points are the elements of mspace m and the distance is mdist m.       *)
(*    Since a function g:real->A may leave mspace m, the predicates state    *)
(*    the membership of the points they talk about:                          *)
(*    tr_shared_spectral_books_is_segment asks g t IN mspace m for t in      *)
(*    [0,1], tr_shared_spectral_books_sector_fraction asks a, b, z IN        *)
(*    mspace m, and the theorems ask the rays a, b to take values in         *)
(*    mspace m on the radii used.                                            *)
(*  - The plane of the parameters is real^2 (the coordinates are p$1, p$2,   *)
(*    the point (r,0) is vector[r; &0]).                                     *)
(*  - A seminorm is a function nrm:real^N->real with                         *)
(*    tr_shared_spectral_books_seminorm nrm; the predicate is defined here   *)
(*    and also used in Tensor/tr_shared_spectral_books_rigidity.ml.          *)
(*  - The segment tr_shared_spectral_books_sector_segment m a b is chosen    *)
(*    by the Hilbert choice operator; that it is a segment from a to b       *)
(*    (TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT) needs the hypothesis         *)
(*    tr_shared_spectral_books_is_geodesic m.                                *)
(*  - Auxiliary lemmas: TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_BOUNDARY_DIST,   *)
(*    _SECTOR_MAP_AFFINE, the chord lemmas (_SECTOR_CHORD_LE,                *)
(*    _SECTOR_CHORD_EQ, _SECTOR_CHORD_DIST_BOUNDARY),                        *)
(*    _SECTOR_CONVEX_SEMINORM_OF_AFFINE, _SECTOR_CONVEX_SECTOR_DOMAIN.       *)
(*                                                                           *)
(* Arithmetic: real and real^2. The file sets prioritize_real() in its       *)
(* preamble and annotates the types of its numeric variables anyway.         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Seminorms on real^N.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_seminorm = new_definition
 `tr_shared_spectral_books_seminorm (nrm:real^N->real) <=>
        (!x y. nrm(x + y) <= nrm x + nrm y) /\
        (!c x. nrm(c % x) = abs c * nrm x)`;;

(* ------------------------------------------------------------------------- *)
(* Segments, geodesic spaces, metric fractions, Busemann convexity.          *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_is_segment = new_definition
 `tr_shared_spectral_books_is_segment (m:A metric) (g:real->A) (x:A) (y:A) <=>
        (!t. t IN real_interval[&0,&1] ==> g t IN mspace m) /\
        g(&0) = x /\ g(&1) = y /\
        (!s t. s IN real_interval[&0,&1] /\ t IN real_interval[&0,&1]
               ==> mdist m (g s,g t) = abs(s - t) * mdist m (x,y))`;;

let tr_shared_spectral_books_is_geodesic = new_definition
 `tr_shared_spectral_books_is_geodesic (m:A metric) <=>
        !x y. x IN mspace m /\ y IN mspace m
              ==> ?g. tr_shared_spectral_books_is_segment m g x y`;;

let tr_shared_spectral_books_sector_fraction = new_definition
 `tr_shared_spectral_books_sector_fraction (m:A metric) (a:A) (b:A) (z:A) (t:real) <=>
        a IN mspace m /\ b IN mspace m /\ z IN mspace m /\
        mdist m (a,z) = t * mdist m (a,b) /\
        mdist m (z,b) = (&1 - t) * mdist m (a,b)`;;

let tr_shared_spectral_books_sector_busemann = new_definition
 `tr_shared_spectral_books_sector_busemann (m:A metric) <=>
        !a b a' b' z w t.
          t IN real_interval[&0,&1] /\
          tr_shared_spectral_books_sector_fraction m a b z t /\
          tr_shared_spectral_books_sector_fraction m a' b' w t
          ==> mdist m (z,w) <= (&1 - t) * mdist m (a,a') + t * mdist m (b,b')`;;

let tr_shared_spectral_books_sector_segment = new_definition
 `tr_shared_spectral_books_sector_segment (m:A metric) (a:A) (b:A) =
        @g. tr_shared_spectral_books_is_segment m g a b`;;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT = prove
 (`!(m:A metric) a b.
        tr_shared_spectral_books_is_geodesic m /\ a IN mspace m /\ b IN mspace m
        ==> tr_shared_spectral_books_is_segment m
              (tr_shared_spectral_books_sector_segment m a b) a b`,
  REWRITE_TAC[tr_shared_spectral_books_is_geodesic;
              tr_shared_spectral_books_sector_segment] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT_FRACTION = prove
 (`!(m:A metric) a b t.
        tr_shared_spectral_books_is_geodesic m /\
        a IN mspace m /\ b IN mspace m /\ t IN real_interval[&0,&1]
        ==> tr_shared_spectral_books_sector_fraction m a b
              (tr_shared_spectral_books_sector_segment m a b t) t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT) THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_is_segment;
                  tr_shared_spectral_books_sector_fraction] THEN
  SPEC_TAC(`tr_shared_spectral_books_sector_segment (m:A metric) a b`,
           `g:real->A`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`&0`; `t:real`] th) THEN
                          MP_TAC(SPECL [`t:real`; `&1`] th)) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
  ASM_SMT_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_BUSEMANN_FRACTION_UNIQUE = prove
 (`!(m:A metric) a b z w t.
        tr_shared_spectral_books_sector_busemann m /\
        t IN real_interval[&0,&1] /\
        tr_shared_spectral_books_sector_fraction m a b z t /\
        tr_shared_spectral_books_sector_fraction m a b w t
        ==> z = w`,
  ASM_SMT_TAC[tr_shared_spectral_books_sector_busemann; tr_shared_spectral_books_sector_fraction;
    MDIST_0; MDIST_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The parameter domain and the sector map.  At the origin the parameter     *)
(* 0 / 0 is zero.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_sector_domain = new_definition
 `tr_shared_spectral_books_sector_domain (d:real->bool) =
        {p:real^2 | &0 <= p$1 /\ &0 <= p$2 /\ p$1 + p$2 IN d}`;;

let tr_shared_spectral_books_sector_map = new_definition
 `tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) (p:real^2) =
        tr_shared_spectral_books_sector_segment m (a(p$1 + p$2)) (b(p$1 + p$2))
          (p$2 / (p$1 + p$2))`;;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_AXES = prove
 (`!(m:A metric) (a:real->A) (b:real->A) d c r.
        tr_shared_spectral_books_is_geodesic m /\
        (!s. s IN d ==> a s IN mspace m /\ b s IN mspace m) /\
        (!s. s IN d ==> mdist m (a s,b s) = c * s) /\
        &0 <= r /\ r IN d
        ==> tr_shared_spectral_books_sector_map m a b (vector[r; &0]) = a r /\
            tr_shared_spectral_books_sector_map m a b (vector[&0; r]) = b r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_sector_map; VECTOR_2;
              REAL_ADD_RID; REAL_ADD_LID; real_div; REAL_MUL_LZERO] THEN
  MP_TAC(ISPECL [`m:A metric`; `(a:real->A) r`; `(b:real->A) r`]
    TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT) THEN
  ASM_SMT_TAC[tr_shared_spectral_books_is_segment; MDIST_0; REAL_MUL_RINV]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_DOMAIN_ICC_INTERIOR_NONEMPTY = prove
 (`!R. &0 < R
       ==> ~(interior(tr_shared_spectral_books_sector_domain
                        (real_interval[&0,R])) = {})`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `vector[R / &4; R / &4]:real^2` THEN
  REWRITE_TAC[IN_INTERIOR] THEN EXISTS_TAC `R / &8` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_BALL; tr_shared_spectral_books_sector_domain;
              IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `p:real^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`vector[R / &4; R / &4] - p:real^2`; `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL [`vector[R / &4; R / &4] - p:real^2`; `2`] COMPONENT_LE_NORM) THEN
  ASM_SMT_TAC[VECTOR_SUB_COMPONENT; VECTOR_2; dist]);;

(* ------------------------------------------------------------------------- *)
(* Distances in the bounded sector, edges included, come from one seminorm.  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: the ratio of the sector map, distances to the boundary  *)
(* rays, radial fractions.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_RATIO_MEM = prove
 (`!u v. &0 <= u /\ &0 <= v ==> v / (u + v) IN real_interval[&0,&1]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ASM_CASES_TAC `u + v = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_POS];
    SUBGOAL_THEN `&0 < u + v` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_ADD; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_BOUNDARY_DIST = prove
 (`!(m:A metric) (a:real->A) (b:real->A) d c p.
        tr_shared_spectral_books_is_geodesic m /\
        (!s. s IN d ==> a s IN mspace m /\ b s IN mspace m) /\
        (!s. s IN d ==> mdist m (a s,b s) = c * s) /\
        p IN tr_shared_spectral_books_sector_domain d
        ==> tr_shared_spectral_books_sector_map m a b p IN mspace m /\
            mdist m (a(p$1 + p$2),tr_shared_spectral_books_sector_map m a b p) =
            c * p$2 /\
            mdist m (tr_shared_spectral_books_sector_map m a b p,b(p$1 + p$2)) =
            c * p$1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_sector_domain; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_sector_map] THEN
  MP_TAC(ISPECL [`m:A metric`; `(a:real->A)((p:real^2)$1 + p$2)`;
                 `(b:real->A)((p:real^2)$1 + p$2)`; `(p:real^2)$2 / (p$1 + p$2)`]
    TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT_FRACTION) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_SECTOR_RATIO_MEM;
               tr_shared_spectral_books_sector_fraction] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(p:real^2)$1 + p$2 = &0` THENL
   [ASM_SMT_TAC[];
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_RADIAL_FRACTION = prove
 (`!(m:A metric) (a:real->A) d aa r s t.
        (!x. x IN d ==> a x IN mspace m) /\
        (!x y. x IN d /\ y IN d ==> mdist m (a x,a y) = abs(x - y) * aa) /\
        r IN d /\ s IN d /\ t IN real_interval[&0,&1] /\
        (&1 - t) * r + t * s IN d
        ==> tr_shared_spectral_books_sector_fraction m (a r) (a s)
              (a((&1 - t) * r + t * s)) t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_sector_fraction] THEN
  ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
  REWRITE_TAC[REAL_ARITH `r - ((&1 - t) * r + t * s) = t * (r - s)`;
              REAL_ARITH `((&1 - t) * r + t * s) - s = (&1 - t) * (r - s)`;
              REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> abs t = t`;
               REAL_ARITH `t <= &1 ==> abs(&1 - t) = &1 - t`] THEN
  REAL_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* Internal lemmas: the sector map intertwines affine and geodesic           *)
(* interpolation (TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_AFFINE); chords and    *)
(* the seminorm of a constant-speed affine map on a convex set with interior *)
(* (TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_LE, _SECTOR_CHORD_EQ,              *)
(* _SECTOR_SEMINORM_OF_INTERIOR_CHORDS, _SECTOR_CHORD_DIST_BOUNDARY,         *)
(* _SECTOR_CONVEX_SEMINORM_OF_AFFINE and _SECTOR_CONVEX_SECTOR_DOMAIN).      *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_AFFINE = prove
 (`!(m:A metric) (a:real->A) (b:real->A) aa bb c R p q t.
     tr_shared_spectral_books_is_geodesic m /\
     tr_shared_spectral_books_sector_busemann m /\
     (!r. r IN real_interval[&0,R] ==> a r IN mspace m /\ b r IN mspace m) /\
     (!r s. r IN real_interval[&0,R] /\ s IN real_interval[&0,R]
            ==> mdist m (a r,a s) = abs(r - s) * aa) /\
     (!r s. r IN real_interval[&0,R] /\ s IN real_interval[&0,R]
            ==> mdist m (b r,b s) = abs(r - s) * bb) /\
     (!r. r IN real_interval[&0,R] ==> mdist m (a r,b r) = c * r) /\
     p IN tr_shared_spectral_books_sector_domain (real_interval[&0,R]) /\
     q IN tr_shared_spectral_books_sector_domain (real_interval[&0,R]) /\
     t IN real_interval[&0,&1]
     ==> tr_shared_spectral_books_sector_map m a b ((&1 - t) % p + t % q) =
         tr_shared_spectral_books_sector_segment m
           (tr_shared_spectral_books_sector_map m a b p)
           (tr_shared_spectral_books_sector_map m a b q) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `(k:real^2) = (&1 - t) % (p:real^2) + t % (q:real^2)` THEN
  SUBGOAL_THEN
   `(k:real^2) IN tr_shared_spectral_books_sector_domain (real_interval[&0,R]) /\
    k$1 + k$2 = (&1 - t) * ((p:real^2)$1 + p$2) + t * ((q:real^2)$1 + q$2) /\
    c * k$2 = (&1 - t) * (c * p$2) + t * (c * q$2) /\
    c * k$1 = (&1 - t) * (c * p$1) + t * (c * q$1) /\
    &0 <= k$1 /\ &0 <= k$2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_shared_spectral_books_sector_domain;
                                IN_ELIM_THM; IN_REAL_INTERVAL]) THEN
    REWRITE_TAC[tr_shared_spectral_books_sector_domain; IN_ELIM_THM;
                IN_REAL_INTERVAL; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SUBGOAL_THEN
     `&0 <= (&1 - t) * (p:real^2)$1 /\ &0 <= t * (q:real^2)$1 /\
      &0 <= (&1 - t) * p$2 /\ &0 <= t * q$2 /\
      (&1 - t) * (p$1 + p$2) <= (&1 - t) * R /\ t * (q$1 + q$2) <= t * R`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:real^2)$1 + p$2 IN real_interval[&0,R] /\
    (q:real^2)$1 + q$2 IN real_interval[&0,R] /\
    (k:real^2)$1 + k$2 IN real_interval[&0,R]`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[tr_shared_spectral_books_sector_domain;
                                IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A metric`; `a:real->A`; `b:real->A`;
                 `real_interval[&0,R]`; `c:real`]
         TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_BOUNDARY_DIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `p:real^2` th) THEN MP_TAC(SPEC `q:real^2` th) THEN
    MP_TAC(SPEC `k:real^2` th)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MAP_EVERY ABBREV_TAC
   [`P = tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) p`;
    `Q = tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) q`;
    `w = tr_shared_spectral_books_sector_segment (m:A metric) P Q t`] THEN
  MP_TAC(ISPECL [`m:A metric`; `P:A`; `Q:A`; `t:real`]
    TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_shared_spectral_books_sector_fraction m ((a:real->A) ((p:real^2)$1 + p$2))
      (a ((q:real^2)$1 + q$2)) (a ((k:real^2)$1 + k$2)) t /\
    tr_shared_spectral_books_sector_fraction m ((b:real->A) ((p:real^2)$1 + p$2))
      (b ((q:real^2)$1 + q$2)) (b ((k:real^2)$1 + k$2)) t`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A metric`; `a:real->A`; `real_interval[&0,R]`; `aa:real`;
                     `(p:real^2)$1 + p$2`; `(q:real^2)$1 + q$2`; `t:real`]
             TR_SHARED_SPECTRAL_BOOKS_SECTOR_RADIAL_FRACTION);
      MP_TAC(ISPECL [`m:A metric`; `b:real->A`; `real_interval[&0,R]`; `bb:real`;
                     `(p:real^2)$1 + p$2`; `(q:real^2)$1 + q$2`; `t:real`]
             TR_SHARED_SPECTRAL_BOOKS_SECTOR_RADIAL_FRACTION)] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(a:real->A) ((p:real^2)$1 + p$2)`; `(a:real->A) ((q:real^2)$1 + q$2)`; `P:A`; `Q:A`;
    `(a:real->A) ((k:real^2)$1 + k$2)`; `w:A`; `t:real`] o
   REWRITE_RULE[tr_shared_spectral_books_sector_busemann]) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`P:A`; `Q:A`; `(b:real->A) ((p:real^2)$1 + p$2)`; `(b:real->A) ((q:real^2)$1 + q$2)`;
    `w:A`; `(b:real->A) ((k:real^2)$1 + k$2)`; `t:real`] o
   REWRITE_RULE[tr_shared_spectral_books_sector_busemann]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:A) IN mspace m` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_sector_fraction];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A metric`; `(a:real->A) ((k:real^2)$1 + k$2)`; `w:A`;
                 `(b:real->A) ((k:real^2)$1 + k$2)`] MDIST_TRIANGLE) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mdist (m:A metric) ((a:real->A) ((k:real^2)$1 + k$2),w:A) = c * k$2 /\
    mdist m (w,(b:real->A) (k$1 + k$2)) = c * k$1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
    `(k:real^2)$1 + k$2 =
     (&1 - t) * ((p:real^2)$1 + p$2) + t * ((q:real^2)$1 + q$2)`)) THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_BUSEMANN_FRACTION_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`m:A metric`; `(a:real->A) ((k:real^2)$1 + k$2)`;
                        `(b:real->A) ((k:real^2)$1 + k$2)`;
                        `(k:real^2)$2 / (k$1 + k$2)`] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_SECTOR_RATIO_MEM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_sector_map;
     TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT_FRACTION; TR_SHARED_SPECTRAL_BOOKS_SECTOR_RATIO_MEM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_shared_spectral_books_sector_fraction] THEN
  REWRITE_TAC[GSYM(ASSUME
   `c * (k:real^2)$2 = (&1 - t) * (c * (p:real^2)$2) + t * (c * (q:real^2)$2)`);
              GSYM(ASSUME
   `c * (k:real^2)$1 = (&1 - t) * (c * (p:real^2)$1) + t * (c * (q:real^2)$1)`)] THEN
  ASM_CASES_TAC `(k:real^2)$1 + k$2 = &0` THENL
   [ASM_SMT_TAC[];
    POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_LE = prove
 (`!(m:A metric) (h:real^N->A) cc p q r s c.
        (!x. x IN cc ==> h x IN mspace m) /\
        (!p q t. p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                 ==> mdist m (h p,h((&1 - t) % p + t % q)) =
                     t * mdist m (h p,h q)) /\
        (!z p q t. z IN cc /\ p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                   ==> mdist m (h((&1 - t) % z + t % p),h((&1 - t) % z + t % q)) <=
                       t * mdist m (h p,h q)) /\
        p IN interior cc /\ q IN cc /\ r IN cc /\ s IN cc /\ &0 < c /\
        q - p = c % (s - r)
        ==> mdist m (h p,h q) <= c * mdist m (h r,h s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_INTERIOR]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:real^N) IN cc` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTERIOR_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `?t. &0 < t /\ t <= &1 / &2 /\ t <= c / &2 /\
                   t * (&4 * (norm(p - r:real^N) + &1)) <= e`
  (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `&0 < &4 * (norm(p - r:real^N) + &1)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `p - r:real^N` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `min (&1 / &2) (min (c / &2) (e / (&4 * (norm(p - r:real^N) + &1))))` THEN
    ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `z:real^N = inv(&1 - t) % (p - t % r)` THEN
  SUBGOAL_THEN `(z:real^N) IN cc` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_BALL; dist] THEN EXPAND_TAC "z" THEN
    SUBGOAL_THEN `(p:real^N) - inv(&1 - t) % (p - t % r) =
                  --(t / (&1 - t)) % (p - r)` SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_ARITH `p - a % (p - t % r):real^N = (&1 - a) % p + (a * t) % r`;
                  VECTOR_ARITH `--b % (p - r:real^N) = --b % p + b % r`] THEN
      BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `t <= &1 / &2` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_NEG] THEN
    SUBGOAL_THEN `abs(t / (&1 - t)) <= &2 * t` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < &1 - t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
                   REAL_LE_LDIV_EQ] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < t /\ &0 <= t * (&1 - &2 * t) ==> t <= (&2 * t) * (&1 - t)`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(&2 * t) * norm(p - r:real^N)` THEN ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - t) % (z:real^N) + t % r = p /\
                (&1 - t) % z + t % s = (&1 - t / c) % p + (t / c) % q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `(&1 - t) * inv(&1 - t) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[VECTOR_MUL_LID] THEN CONJ_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(q:real^N) = p + c % (s - r)` SUBST1_TAC THENL
     [UNDISCH_TAC `(q:real^N) - p = c % (s - r)` THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC; VECTOR_SUB_LDISTRIB] THEN
    SUBGOAL_THEN `t / c * c = t` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:real^N`; `r:real^N`; `s:real^N`; `t:real`]) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^N`; `q:real^N`; `t / c`]) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `t * mdist m ((h:real^N->A) p,h q) <= t * (c * mdist m (h r,h s))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `c * (t / c * mdist m ((h:real^N->A) p,h q))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_SYM; REAL_LE_LMUL]];
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_EQ = prove
 (`!(m:A metric) (h:real^N->A) cc p q r s c.
        (!x. x IN cc ==> h x IN mspace m) /\
        (!p q t. p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                 ==> mdist m (h p,h((&1 - t) % p + t % q)) =
                     t * mdist m (h p,h q)) /\
        (!z p q t. z IN cc /\ p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                   ==> mdist m (h((&1 - t) % z + t % p),h((&1 - t) % z + t % q)) <=
                       t * mdist m (h p,h q)) /\
        p IN interior cc /\ q IN cc /\ r IN interior cc /\ s IN cc /\ &0 < c /\
        q - p = c % (s - r)
        ==> mdist m (h p,h q) = c * mdist m (h r,h s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^N) IN cc /\ (r:real^N) IN cc` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTERIOR_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_LE THEN EXISTS_TAC `cc:real^N->bool` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`m:A metric`; `h:real^N->A`; `cc:real^N->bool`;
                   `r:real^N`; `s:real^N`; `p:real^N`; `q:real^N`; `inv c:real`]
           TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_LE) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
      DISCH_TAC] THEN
    SUBGOAL_THEN `c * mdist m ((h:real^N->A) r,h s) <=
                  c * (inv c * mdist m (h p,h q))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                   REAL_MUL_LID]]]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_BALL_STEP = prove
 (`!(u:real^N->bool) c0 e v t.
        ball(c0,e) SUBSET u /\ &0 < e /\ &0 <= t /\ t * (norm v + &1) <= e / &2
        ==> c0 + t % v IN u`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[IN_BALL; dist; VECTOR_ARITH `c0 - (c0 + t % v):real^N = --(t % v)`;
              NORM_NEG; NORM_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> abs t = t`] THEN
  ASM_SMT_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEMINORM_OF_INTERIOR_CHORDS = prove
 (`!(m:A metric) (h:real^N->A) u.
        open u /\ ~(u = {}) /\
        (!x. x IN u ==> h x IN mspace m) /\
        (!p q r s c. p IN u /\ q IN u /\ r IN u /\ s IN u /\ &0 < c /\
                     q - p = c % (s - r)
                     ==> mdist m (h p,h q) = c * mdist m (h r,h s))
        ==> ?nrm. tr_shared_spectral_books_seminorm nrm /\
                  !p q. p IN u /\ q IN u ==> mdist m (h p,h q) = nrm(p - q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ms") (LABEL_TAC "chord")))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:real^N`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `c0:real^N` o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `kk = \v:real^N. e / (&2 * (norm v + &1))` THEN
  SUBGOAL_THEN `!v:real^N. &0 < kk v /\ c0 + kk v % v IN u` (LABEL_TAC "kk") THENL
   [GEN_TAC THEN EXPAND_TAC "kk" THEN
    SUBGOAL_THEN `&0 < &2 * (norm(v:real^N) + &1)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `v:real^N` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_BALL_STEP THEN
    EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < &2 * (norm(v:real^N) + &1)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `f = \v:real^N. mdist m ((h:real^N->A) c0,h(c0 + kk v % v)) / kk v` THEN
  SUBGOAL_THEN
   `!p q c v. p IN u /\ q IN u /\ &0 < c /\ q - p = c % v
              ==> mdist m ((h:real^N->A) p,h q) = c * (f:real^N->real) v`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "f" THEN
    USE_THEN "kk" (STRIP_ASSUME_TAC o SPEC `v:real^N`) THEN
    USE_THEN "chord" (MP_TAC o SPECL [`p:real^N`; `q:real^N`; `c0:real^N`;
                                     `c0 + (kk:real^N->real) v % v`;
                                     `c / (kk:real^N->real) v`]) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN ANTS_TAC THENL
     [REWRITE_TAC[VECTOR_ARITH `(c0 + k % v) - c0:real^N = k % v`] THEN
      REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
      SUBGOAL_THEN `c / (kk:real^N->real) v * kk v = c` (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `&0 < (kk:real^N->real) v` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:real^N. mdist m ((h:real^N->A) c0,h(c0 + kk v % v)) = kk v * f v`
  (LABEL_TAC "kkf") THENL
   [GEN_TAC THEN USE_THEN "rep" MATCH_MP_TAC THEN
    USE_THEN "kk" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^N->real) (vec 0) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID; MDIST_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:real^N. (f:real^N->real)(--v) = f v` ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "kk" (STRIP_ASSUME_TAC o SPEC `v:real^N`) THEN
    USE_THEN "rep" (MP_TAC o SPECL [`c0 + (kk:real^N->real) v % v`; `c0:real^N`;
                                   `(kk:real^N->real) v`; `--v:real^N`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`m:A metric`; `(h:real^N->A) c0`;
                   `(h:real^N->A)(c0 + kk v % v)`] MDIST_SYM) THEN
    USE_THEN "ms" (fun th -> ASM_SIMP_TAC[]) THEN
    MP_TAC(MATCH_MP REAL_LT_IMP_NZ (ASSUME `&0 < (kk:real^N->real) v`)) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a v:real^N. &0 < a ==> (f:real^N->real)(a % v) = a * f v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "kk" (STRIP_ASSUME_TAC o SPEC `a % v:real^N`) THEN
    USE_THEN "rep" (MP_TAC o SPECL [`c0:real^N`; `c0 + (kk:real^N->real)(a % v) % a % v`;
                                   `(kk:real^N->real)(a % v) * a`; `v:real^N`]) THEN
    ASM_SIMP_TAC[REAL_LT_MUL] THEN ANTS_TAC THENL
     [REWRITE_TAC[VECTOR_MUL_ASSOC] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(MATCH_MP REAL_LT_IMP_NZ (ASSUME `&0 < (kk:real^N->real)(a % v)`)) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!v w:real^N. (f:real^N->real)(v + w) <= f v + f w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `&0 < &2 * (norm(v:real^N) + norm(w:real^N) + &1)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NORM_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?t. &0 < t /\ c0 + t % v IN u /\ c0 + t % (v + w) IN (u:real^N->bool)`
    (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `e / (&2 * (norm(v:real^N) + norm(w:real^N) + &1))` THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN CONJ_TAC THEN
      MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_BALL_STEP THEN
      EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `e / (&2 * (norm(v:real^N) + norm(w:real^N) + &1)) *
                  (norm(v:real^N) + norm(w:real^N) + &1)` THEN
      (CONJ_TAC THENL
        [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LT_DIV; NORM_TRIANGLE; NORM_POS_LE];
         MATCH_MP_TAC REAL_EQ_IMP_LE THEN
         UNDISCH_TAC `&0 < &2 * (norm(v:real^N) + norm(w:real^N) + &1)` THEN
         CONV_TAC REAL_FIELD]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `mdist m ((h:real^N->A) c0,h(c0 + t % (v + w))) = t * (f:real^N->real)(v + w) /\
      mdist m (h c0,h(c0 + t % v)) = t * f v /\
      mdist m (h(c0 + t % v),h(c0 + t % (v + w))) = t * f w`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "rep" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A metric`; `(h:real^N->A) c0`; `(h:real^N->A)(c0 + t % v)`;
                   `(h:real^N->A)(c0 + t % (v + w))`] MDIST_TRIANGLE) THEN
    ASM_SMT_TAC[REAL_ADD_LDISTRIB; REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `f:real^N->real` THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_seminorm] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c:real`; `x:real^N`] THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (SPECL [`c:real`; `&0`] REAL_LT_TOTAL) THENL
     [ASM_REWRITE_TAC[VECTOR_MUL_LZERO; REAL_ABS_0; REAL_MUL_LZERO];
      SUBGOAL_THEN `c % (x:real^N) = (--c) % --x` SUBST1_TAC THENL
       [VECTOR_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[] THEN UNDISCH_TAC `&0 < c` THEN REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`p:real^N`; `q:real^N`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A metric`; `(h:real^N->A) p`; `(h:real^N->A) q`] MDIST_SYM) THEN
    USE_THEN "ms" (fun th -> ASM_SIMP_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    USE_THEN "rep" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[REAL_LT_01; VECTOR_MUL_LID]]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_SMALL = prove
 (`!x y. (!t. &0 < t /\ t < &1 ==> abs x <= t * y) ==> x = &0`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN
  EXISTS_TAC `min (&1 / &2) (abs x / (&2 * (abs y + &1)))` THEN
  SUBGOAL_THEN `&0 < abs x /\ &0 < &2 * (abs y + &1)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `min (&1 / &2) (abs x / (&2 * (abs y + &1))) * (abs y + &1)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LT_DIV; REAL_LE_LMUL];
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `abs x / (&2 * (abs y + &1)) * (abs y + &1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `abs x / (&2 * (abs y + &1)) * (abs y + &1) = abs x / &2`
        SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < &2 * (abs y + &1)` THEN CONV_TAC REAL_FIELD;
          UNDISCH_TAC `&0 < abs x` THEN REAL_ARITH_TAC]]]]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_DIST_BOUNDARY = prove
 (`!(m:A metric) (h:real^N->A) cc nrm.
        convex cc /\ ~(interior cc = {}) /\
        (!x. x IN cc ==> h x IN mspace m) /\
        (!p q t. p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                 ==> mdist m (h p,h((&1 - t) % p + t % q)) =
                     t * mdist m (h p,h q)) /\
        tr_shared_spectral_books_seminorm nrm /\
        (!p q. p IN interior cc /\ q IN interior cc
               ==> mdist m (h p,h q) = nrm(p - q))
        ==> !p q. p IN cc /\ q IN cc ==> mdist m (h p,h q) = nrm(p - q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ms") (CONJUNCTS_THEN2 (LABEL_TAC "seg")
     (CONJUNCTS_THEN2 (LABEL_TAC "nrm") (LABEL_TAC "int")))))) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `c0:real^N`) THEN
  SUBGOAL_THEN `(c0:real^N) IN cc` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTERIOR_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x t. x IN cc /\ &0 < t /\ t <= &1
          ==> (&1 - t) % x + t % (c0:real^N) IN interior cc`
  (LABEL_TAC "shrink") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`cc:real^N->bool`; `t:real`; `x:real^N`; `c0:real^N`]
           IN_INTERIOR_CLOSURE_CONVEX_SHRINK) THEN
    ASM_SIMP_TAC[REWRITE_RULE[SUBSET] CLOSURE_SUBSET] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:real^N`; `q:real^N`] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_SMALL THEN
  EXISTS_TAC `mdist m ((h:real^N->A) p,h c0) + mdist m (h q,h c0) +
              abs(nrm(p - q:real^N))` THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `mdist m ((h:real^N->A) p,h((&1 - t) % p + t % c0)) = t * mdist m (h p,h c0) /\
    mdist m ((h:real^N->A) q,h((&1 - t) % q + t % c0)) = t * mdist m (h q,h c0) /\
    mdist m ((h:real^N->A)((&1 - t) % p + t % c0),h((&1 - t) % q + t % c0)) =
    (&1 - t) * nrm(p - q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN_REAL_INTERVAL];
      ASM_SMT_TAC[IN_REAL_INTERVAL];
      USE_THEN "int" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[VECTOR_ARITH
       `((&1 - t) % p + t % c0) - ((&1 - t) % q + t % c0):real^N = (&1 - t) % (p - q)`] THEN
      USE_THEN "nrm" (fun th -> REWRITE_TAC[CONJUNCT2(REWRITE_RULE
        [tr_shared_spectral_books_seminorm] th)]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:real^N->A) p IN mspace m /\ (h:real^N->A) q IN mspace m /\
    (h:real^N->A)((&1 - t) % p + t % c0) IN mspace m /\
    (h:real^N->A)((&1 - t) % q + t % c0) IN mspace m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTERIOR_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`P = (h:real^N->A) p`; `Q = (h:real^N->A) q`;
    `P' = (h:real^N->A)((&1 - t) % p + t % c0)`;
    `Q' = (h:real^N->A)((&1 - t) % q + t % c0)`] THEN
  MP_TAC(ISPECL [`m:A metric`; `P:A`; `P':A`; `Q:A`] MDIST_TRIANGLE) THEN
  MP_TAC(ISPECL [`m:A metric`; `P':A`; `Q':A`; `Q:A`] MDIST_TRIANGLE) THEN
  MP_TAC(ISPECL [`m:A metric`; `P':A`; `P:A`; `Q':A`] MDIST_TRIANGLE) THEN
  MP_TAC(ISPECL [`m:A metric`; `P:A`; `Q:A`; `Q':A`] MDIST_TRIANGLE) THEN
  MP_TAC(ISPECL [`m:A metric`; `Q:A`; `Q':A`] MDIST_SYM) THEN
  MP_TAC(ISPECL [`m:A metric`; `P:A`; `P':A`] MDIST_SYM) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `t * nrm(p - q:real^N) <= t * abs(nrm(p - q)) /\
                --(t * nrm(p - q:real^N)) <= t * abs(nrm(p - q))`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--(t * x) = t * --x`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_CONVEX_SEMINORM_OF_AFFINE = prove
 (`!(m:A metric) (h:real^N->A) cc.
        convex cc /\ ~(interior cc = {}) /\
        (!x. x IN cc ==> h x IN mspace m) /\
        (!p q t. p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                 ==> mdist m (h p,h((&1 - t) % p + t % q)) =
                     t * mdist m (h p,h q)) /\
        (!z p q t. z IN cc /\ p IN cc /\ q IN cc /\ t IN real_interval[&0,&1]
                   ==> mdist m (h((&1 - t) % z + t % p),h((&1 - t) % z + t % q)) <=
                       t * mdist m (h p,h q))
        ==> ?nrm. tr_shared_spectral_books_seminorm nrm /\
                  !p q. p IN cc /\ q IN cc ==> mdist m (h p,h q) = nrm(p - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A metric`; `h:real^N->A`; `interior cc:real^N->bool`]
         TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEMINORM_OF_INTERIOR_CHORDS) THEN
  ASM_REWRITE_TAC[OPEN_INTERIOR] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[REWRITE_RULE[SUBSET] INTERIOR_SUBSET]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_EQ THEN
    EXISTS_TAC `cc:real^N->bool` THEN
    ASM_SIMP_TAC[REWRITE_RULE[SUBSET] INTERIOR_SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `nrm:real^N->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `nrm:real^N->real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_CHORD_DIST_BOUNDARY THEN ASM_REWRITE_TAC[]]);;

let TR_SHARED_SPECTRAL_BOOKS_SECTOR_CONVEX_SECTOR_DOMAIN = prove
 (`!R. convex(tr_shared_spectral_books_sector_domain(real_interval[&0,R]))`,
  GEN_TAC THEN
  REWRITE_TAC[convex; tr_shared_spectral_books_sector_domain; IN_ELIM_THM;
              IN_REAL_INTERVAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`x:real^2`; `y:real^2`; `u:real`; `v:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= u * (x:real^2)$1 /\ &0 <= v * (y:real^2)$1 /\
    &0 <= u * x$2 /\ &0 <= v * y$2 /\
    u * (x$1 + x$2) <= u * R /\ v * (y$1 + y$2) <= v * R /\
    u * R + v * R = R`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC) THEN
    UNDISCH_TAC `u + v = &1` THEN CONV_TAC REAL_RING;
    ASM_REAL_ARITH_TAC]);;


let TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_TRIANGLE_SEMINORM = prove
 (`!(m:A metric) (a:real->A) (b:real->A) aa bb c R.
        tr_shared_spectral_books_is_geodesic m /\
        tr_shared_spectral_books_sector_busemann m /\
        &0 < R /\
        (!r. r IN real_interval[&0,R] ==> a r IN mspace m /\ b r IN mspace m) /\
        (!r s. r IN real_interval[&0,R] /\ s IN real_interval[&0,R]
               ==> mdist m (a r,a s) = abs(r - s) * aa) /\
        (!r s. r IN real_interval[&0,R] /\ s IN real_interval[&0,R]
               ==> mdist m (b r,b s) = abs(r - s) * bb) /\
        (!r. r IN real_interval[&0,R] ==> mdist m (a r,b r) = c * r)
        ==> ?nrm:real^2->real.
              tr_shared_spectral_books_seminorm nrm /\
              !p q. p IN tr_shared_spectral_books_sector_domain (real_interval[&0,R]) /\
                    q IN tr_shared_spectral_books_sector_domain (real_interval[&0,R])
                    ==> mdist m (tr_shared_spectral_books_sector_map m a b p,
                                 tr_shared_spectral_books_sector_map m a b q) =
                        nrm(p - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_CONVEX_SEMINORM_OF_AFFINE THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_SECTOR_CONVEX_SECTOR_DOMAIN;
               TR_SHARED_SPECTRAL_BOOKS_SECTOR_DOMAIN_ICC_INTERIOR_NONEMPTY] THEN
  SUBGOAL_THEN
   `!p. p IN tr_shared_spectral_books_sector_domain (real_interval[&0,R])
        ==> tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) p
            IN mspace m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_BOUNDARY_DIST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q t. p IN tr_shared_spectral_books_sector_domain (real_interval[&0,R]) /\
            q IN tr_shared_spectral_books_sector_domain (real_interval[&0,R]) /\
            t IN real_interval[&0,&1]
            ==> tr_shared_spectral_books_sector_fraction m
                  (tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) p)
                  (tr_shared_spectral_books_sector_map m a b q)
                  (tr_shared_spectral_books_sector_map m a b ((&1 - t) % p + t % q)) t`
  (LABEL_TAC "frac") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_SECTOR_MAP_AFFINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_SEGMENT_FRACTION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_sector_fraction];
    REPEAT STRIP_TAC THEN
    USE_THEN "frac" (MP_TAC o SPECL [`z:real^2`; `p:real^2`; `t:real`]) THEN
    USE_THEN "frac" (MP_TAC o SPECL [`z:real^2`; `q:real^2`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) z`;
      `tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) p`;
      `tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) z`;
      `tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A) q`;
      `tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A)
         ((&1 - t) % z + t % p)`;
      `tr_shared_spectral_books_sector_map (m:A metric) (a:real->A) (b:real->A)
         ((&1 - t) % z + t % q)`; `t:real`] o
     REWRITE_RULE[tr_shared_spectral_books_sector_busemann]) THEN
    ASM_SIMP_TAC[MDIST_REFL; REAL_MUL_RZERO; REAL_ADD_LID]]);;

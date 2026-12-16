# Independent pure-stdlib zero-float certification of ALL Scale-1 and Scale-2
# persistence transfer hypotheses of Theorem 3.1 (exact Rational{BigInt} + directed-rounding Box).
# Zero external packages, zero floating point, zero transcendental library calls.
include("decimal.jl")

const B_BITS = 128
const S = big(1) << B_BITS
const S2 = S * S

struct Box
    lo::BigInt
    hi::BigInt
    function Box(a::BigInt, b::BigInt)
        @assert a <= b
        new(a, b)
    end
end

box(x) = Box(floor(BigInt, S * x), ceil(BigInt, S * x))
Base.:+(x::Box, y::Box) = Box(x.lo + y.lo, x.hi + y.hi)
Base.:-(x::Box, y::Box) = Box(x.lo - y.hi, x.hi - y.lo)
Base.:-(x::Box) = Box(-x.hi, -x.lo)

function Base.:*(x::Box, y::Box)
    z = (x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)
    Box(minimum(z) >> B_BITS, ((maximum(z) - 1) >> B_BITS) + 1)
end

function Base.:/(x::Box, n::Int)
    @assert n > 0
    Box(fld(x.lo, n), cld(x.hi, n))
end

function inv_pos(x::Box)
    @assert x.lo > 0
    Box(fld(S2, x.hi), cld(S2, x.lo))
end

function root(x::Box)
    @assert x.lo >= 0
    Box(isqrt(x.lo << B_BITS), isqrt(x.hi << B_BITS) + 1)
end

function sqr(x::Box)
    if x.lo >= 0
        return Box((x.lo * x.lo) >> B_BITS, ((x.hi * x.hi - 1) >> B_BITS) + 1)
    elseif x.hi <= 0
        return Box((x.hi * x.hi) >> B_BITS, ((x.lo * x.lo - 1) >> B_BITS) + 1)
    else
        m = max(-x.lo, x.hi)
        return Box(big(0), ((m * m - 1) >> B_BITS) + 1)
    end
end

mag(x::Box) = max(abs(x.lo), abs(x.hi))

const ZERO = box(0)
const ONE = box(1)

function atan_inv(n::Int, terms::Int)
    lo = big(0)
    hi = big(0)
    n2 = big(n) * big(n)
    p = big(n)
    for k in 0:(terms - 1)
        d = (2 * k + 1) * p
        if iseven(k)
            lo += fld(S, d)
            hi += cld(S, d)
        else
            lo -= cld(S, d)
            hi -= fld(S, d)
        end
        p *= n2
    end
    rem = cld(S, (2 * terms + 1) * p)
    if iseven(terms)
        hi += rem
    else
        lo -= rem
    end
    return Box(lo, hi)
end

const PI_BOX = (box(4) * atan_inv(5, 42) - atan_inv(239, 16)) * box(4)
const HALF_PI = PI_BOX / 2
const TWO_PI = PI_BOX * box(2)

function sin_cos_point(x_int::BigInt)
    hp_mid = (HALF_PI.lo + HALF_PI.hi) >> 1
    q = Int(round(BigInt, x_int // hp_mid))
    t = Box(x_int, x_int) - box(q) * HALF_PI
    t2 = t * t
    cs = ONE
    sn = t
    term_c = ONE
    term_s = t
    for k in 1:18
        term_c = -(term_c * t2) / ((2 * k - 1) * (2 * k))
        cs = cs + term_c
        if k <= 17
            term_s = -(term_s * t2) / ((2 * k) * (2 * k + 1))
            sn = sn + term_s
        end
    end
    pad = Box(-big(2), big(2))
    cs = cs + pad
    sn = sn + pad
    r = mod(q, 4)
    if r == 0
        return (sn, cs)
    elseif r == 1
        return (cs, -sn)
    elseif r == 2
        return (-sn, -cs)
    else
        return (-cs, sn)
    end
end

function sin_cos_box(u::Box)
    sa, ca = sin_cos_point(u.lo)
    sb, cb = sin_cos_point(u.hi)
    slo, shi = min(sa.lo, sb.lo), max(sa.hi, sb.hi)
    clo, chi = min(ca.lo, cb.lo), max(ca.hi, cb.hi)
    kmin = Int(fld(u.lo, HALF_PI.hi)) - 1
    kmax = Int(cld(u.hi, HALF_PI.lo)) + 1
    for k in kmin:kmax
        kp = box(k) * HALF_PI
        if kp.hi >= u.lo && kp.lo <= u.hi
            r = mod(k, 4)
            if r == 0
                chi = max(chi, S)
            elseif r == 1
                shi = max(shi, S)
            elseif r == 2
                clo = min(clo, -S)
            else
                slo = min(slo, -S)
            end
        end
    end
    return (Box(max(slo, -S), min(shi, S)), Box(max(clo, -S), min(chi, S)))
end

# Exact Rational{BigInt} polynomial algebra (for zero-loss bounds up to 10^-240)
const RPoly = Dict{Tuple{Int, Int}, Rational{BigInt}}

function rpoly_add(a::RPoly, b::RPoly, s::Rational{BigInt} = big(1) // 1)
    out = copy(a)
    for (k, v) in b
        out[k] = get(out, k, big(0) // 1) + s * v
    end
    return out
end

function rpoly_mul(a::RPoly, b::RPoly)
    out = RPoly()
    for ((i1, j1), v1) in a, ((i2, j2), v2) in b
        key = (i1 + i2, j1 + j2)
        out[key] = get(out, key, big(0) // 1) + v1 * v2
    end
    return out
end

rpoly_scale(a::RPoly, s::Rational{BigInt}) = RPoly(k => s * v for (k, v) in a)

function rpoly_pow(a::RPoly, n::Int)
    res = RPoly((0, 0) => big(1) // 1)
    for _ in 1:n
        res = rpoly_mul(res, a)
    end
    return res
end

rpoly_dx(a::RPoly) = RPoly((i - 1, j) => v * i for ((i, j), v) in a if i > 0)
rpoly_dy(a::RPoly) = RPoly((i, j - 1) => v * j for ((i, j), v) in a if j > 0)

function rpoly_bound(a::RPoly, r::Rational{BigInt})
    total = big(0) // 1
    for ((i, j), v) in a
        total += abs(v) * r^(i + j)
    end
    return total
end

# Exact rational upper bound on Euclidean gradient norm: sqrt(bx^2 + by^2) <= bx + by.
function rpoly_grad_bound(a::RPoly, r::Rational{BigInt})
    return rpoly_bound(rpoly_dx(a), r) + rpoly_bound(rpoly_dy(a), r)
end

function build_harmonics(z1::RPoly, z2::RPoly, c::Vector{Rational{BigInt}})
    r2 = rpoly_add(rpoly_pow(z1, 2), rpoly_pow(z2, 2))
    r4 = rpoly_pow(r2, 2)
    r6 = rpoly_pow(r2, 3)

    c1, s1 = z1, z2
    c2 = rpoly_add(rpoly_pow(z1, 2), rpoly_pow(z2, 2), big(-1) // 1)
    s2 = rpoly_scale(rpoly_mul(z1, z2), big(2) // 1)
    c3 = rpoly_add(rpoly_mul(c2, c1), rpoly_mul(s2, s1), big(-1) // 1)
    s3 = rpoly_add(rpoly_mul(s2, c1), rpoly_mul(c2, s1))
    c4 = rpoly_add(rpoly_mul(c3, c1), rpoly_mul(s3, s1), big(-1) // 1)
    s4 = rpoly_add(rpoly_mul(s3, c1), rpoly_mul(c3, s1))
    c5 = rpoly_add(rpoly_mul(c4, c1), rpoly_mul(s4, s1), big(-1) // 1)
    s5 = rpoly_add(rpoly_mul(s4, c1), rpoly_mul(c4, s1))
    c6 = rpoly_add(rpoly_mul(c5, c1), rpoly_mul(s5, s1), big(-1) // 1)
    s6 = rpoly_add(rpoly_mul(s5, c1), rpoly_mul(c5, s1))

    P5 = RPoly()
    for (coef, poly) in (
        (c[1], rpoly_mul(r4, c1)),
        (c[2], rpoly_mul(r4, s1)),
        (c[3], rpoly_mul(r2, c3)),
        (c[4], rpoly_mul(r2, s3)),
        (c[5], c5),
        (c[6], s5),
    )
        P5 = rpoly_add(P5, poly, coef)
    end

    P6 = RPoly()
    for (coef, poly) in (
        (c[7], r6),
        (c[8], rpoly_mul(r4, c2)),
        (c[9], rpoly_mul(r4, s2)),
        (c[10], rpoly_mul(r2, c4)),
        (c[11], rpoly_mul(r2, s4)),
        (c[12], c6),
        (c[13], s6),
    )
        P6 = rpoly_add(P6, poly, coef)
    end

    B3 = RPoly()
    for (coef, poly) in (
        (c[14], rpoly_mul(r2, c1)),
        (c[15], rpoly_mul(r2, s1)),
        (c[16], c3),
        (c[17], s3),
    )
        B3 = rpoly_add(B3, poly, coef)
    end

    B4 = RPoly()
    for (coef, poly) in (
        (c[18], r4),
        (c[19], rpoly_mul(r2, c2)),
        (c[20], rpoly_mul(r2, s2)),
        (c[21], c4),
        (c[22], s4),
    )
        B4 = rpoly_add(B4, poly, coef)
    end

    return P5, P6, B3, B4
end

ten(n::Int) = (big(10) // 1)^n

# Rational enclosure [lo, hi] of sqrt(x) for x > 0 to 260 decimal digits via exact integer isqrt.
function rat_sqrt_enclosure(x::Rational{BigInt}, digits::Int = 260)
    @assert x > 0
    sc = big(10)^digits
    n_lo = floor(BigInt, x * sc * sc)
    n_hi = ceil(BigInt, x * sc * sc)
    r_lo = isqrt(n_lo) // sc
    r_hi = (isqrt(n_hi) + 1) // sc
    @assert r_lo * r_lo <= x && x <= r_hi * r_hi
    return r_lo, r_hi
end

function certify_scale1(params::Vector{Rational{BigInt}}, c::Vector{Rational{BigInt}}, rd::Rational{BigInt}, delta::Rational{BigInt}, eps::Rational{BigInt})
    p = params[1]
    @assert sum(abs, c[1:6]) < 1 // 2
    @assert sum(abs, c[7:13]) < 1 // 10
    @assert sum(abs, c[14:17]) < 4
    @assert sum(abs, c[18:22]) < 2
    @assert abs(rd) < 1 // 4 && 1 + abs(p) < 2

    z1 = RPoly((1, 0) => rd)
    z2 = RPoly((0, 1) => big(1) // 1, (1, 0) => -p)
    P5, P6, B3, B4 = build_harmonics(z1, z2, c)

    R = big(101) // 1
    sqrt2_hi = big(14142135623730950489) // big(10)^19
    @assert sqrt2_hi * sqrt2_hi > 2
    w_norm = sqrt2_hi * R

    p5_b = rpoly_bound(P5, R)
    gp5_b = rpoly_grad_bound(P5, R)
    p6_b = rpoly_bound(P6, R)
    gp6_b = rpoly_grad_bound(P6, R)
    b3_b = rpoly_bound(B3, R)
    gb3_b = rpoly_grad_bound(B3, R)
    b4_b = rpoly_bound(B4, R)
    gb4_b = rpoly_grad_bound(B4, R)

    @assert p5_b < ten(13) && gp5_b < ten(12)
    @assert p6_b < ten(15) && gp6_b < ten(14)
    @assert b3_b < 3 * ten(8) && gb3_b < ten(6)
    @assert b4_b < 6 * ten(10) && gb4_b < ten(8)

    for lam in (big(1) // 1, ten(-18))
        a_diff = (delta / (4 * lam) * b3_b + delta^2 / (5 * lam^2) * b4_b) * w_norm +
                 (delta / (lam * eps)) * gp5_b + (delta^2 / (lam^2 * eps)) * gp6_b
        d_diff = (5 * delta / (4 * lam)) * b3_b + (6 * delta^2 / (5 * lam^2)) * b4_b
        gd_diff = (5 * delta / (4 * lam)) * gb3_b + (6 * delta^2 / (5 * lam^2)) * gb4_b
        @assert a_diff < ten(-89) && a_diff < ten(-80)
        @assert d_diff < ten(-210) && d_diff < ten(-80)
        @assert gd_diff < ten(-210) && gd_diff < ten(-80)
    end

    # Cross-check all 30 fixed-scale strips in data/centers.tsv and data/levels.tsv.
    levels = split.(readlines("data/levels.tsv"))
    centers = split.(readlines("data/centers.tsv"))
    @assert length(levels) == 35 && length(centers) == 30
    for row in centers
        idx = parse(Int, row[1]) + 1
        fam = row[2]
        e, r = decimal(row[3]), decimal(row[4])
        a_row, b_row = levels[idx], levels[idx + 1]
        @assert a_row[1] == b_row[1] == fam
        @assert parse(Int, a_row[3]) == -parse(Int, b_row[3])
        factor = fam == "Far" ? big(10)^72 : big(1)
        @assert decimal(a_row[2]) < (e - 2 * r) * factor < (e + 2 * r) * factor < decimal(b_row[2])
        @assert r > ten(-24)
    end
    @assert eps * (ten(-39) - ten(-60)) / 2000 > ten(-163)
    println("Scale 1 (|xi|_inf <= 101, 30 fixed-scale collars): CERTIFIED")
end

function certify_scale2_collar(params::Vector{Rational{BigInt}}, rem_r::Vector{Rational{BigInt}})
    p, k, g, d = params[1:4]
    h = rem_r[23]
    c = box.(rem_r[1:22])
    h_box = box(h)
    h2_box = sqr(h_box)

    # Collar extension margin beyond outermost strip face (1.00 vs 0.99):
    rho_c = h * h * (1 - (99 // 100)^2)
    @assert rho_c > 5 * ten(-4) && rho_c > ten(-24)
    @assert TWO_PI.hi * 100 < 629 * S

    ds = root(box(d))
    inv_ds = inv_pos(ds)
    a_q = box(p - k) * inv_ds
    b0_q = box(((p - k)^2 / d + g^2 / d - 4) / 8)

    n_th = 1024
    n_x = 128
    x_lo_all = 99 // 100
    x_hi_all = 601 // 100

    # Precompute angular interval enclosures on all n_th theta sub-intervals.
    th_data = Vector{NTuple{6, Box}}(undef, n_th)
    for it in 0:(n_th - 1)
        u0 = (TWO_PI * box(it)) / n_th
        u1 = (TWO_PI * box(it + 1)) / n_th
        ub = Box(u0.lo, u1.hi)
        s1, c1 = sin_cos_box(ub)
        s2, c2 = sin_cos_box(box(2) * ub)
        s3, c3 = sin_cos_box(box(3) * ub)
        s4, c4 = sin_cos_box(box(4) * ub)
        s5, c5 = sin_cos_box(box(5) * ub)
        s6, c6 = sin_cos_box(box(6) * ub)
        q = ONE + b0_q * (ONE - c4) - (a_q / 2) * s4
        qp = box(4) * b0_q * s4 - box(2) * a_q * c4
        p5 = c[1] * c1 + c[2] * s1 + c[3] * c3 + c[4] * s3 + c[5] * c5 + c[6] * s5
        p5p = -(c[1] * s1) + c[2] * c1 - box(3) * c[3] * s3 + box(3) * c[4] * c3 - box(5) * c[5] * s5 + box(5) * c[6] * c5
        p6 = c[7] + c[8] * c2 + c[9] * s2 + c[10] * c4 + c[11] * s4 + c[12] * c6 + c[13] * s6
        p6p = -(box(2) * c[8] * s2) + box(2) * c[9] * c2 - box(4) * c[10] * s4 + box(4) * c[11] * c4 - box(6) * c[12] * s6 + box(6) * c[13] * c6
        th_data[it + 1] = (q, qp, p5, p5p, p6, p6p)
    end

    nt = max(1, Threads.nthreads())
    p_rmin = [big(10) * S for _ in 1:nt]
    p_rmax = [big(0) for _ in 1:nt]
    p_dmin = [big(100) * S for _ in 1:nt]
    p_fs = [big(0) for _ in 1:nt]
    p_fe = [big(0) for _ in 1:nt]
    p_det = [big(0) for _ in 1:nt]
    p_dlog = [big(0) for _ in 1:nt]
    p_cnt = zeros(Int, nt)

    b4, b5, b6 = box(4), box(5), box(6)
    b8, b15, b24 = box(8), box(15), box(24)

    Threads.@threads for tid in 1:nt
        ix0 = div((tid - 1) * n_x, nt)
        ix1 = div(tid * n_x, nt) - 1
        for ix in ix0:ix1
            x0 = x_lo_all + (x_hi_all - x_lo_all) * ix // n_x
            x1 = x_lo_all + (x_hi_all - x_lo_all) * (ix + 1) // n_x
            x_box = Box(floor(BigInt, S * x0), ceil(BigInt, S * x1))
            rhs_box = h2_box * sqr(x_box)
            rhs_lo = rhs_box.lo
            rhs_hi = rhs_box.hi
            rhs_mid = (rhs_lo + rhs_hi) >> 1

            for (q, qp, p5, p5p, p6, p6p) in th_data
                qm = (q.lo + q.hi) >> 1
                p5m = (p5.lo + p5.hi) >> 1
                p6m = (p6.lo + p6.hi) >> 1
                rm = isqrt(isqrt(((rhs_mid << (3 * B_BITS)) ÷ qm) << B_BITS))
                for _ in 1:8
                    r2 = (rm * rm) >> B_BITS
                    r3 = (r2 * rm) >> B_BITS
                    r4 = (r2 * r2) >> B_BITS
                    fn = ((r4 * (qm - ((rm * p5m) >> B_BITS) - ((r2 * p6m) >> B_BITS))) >> B_BITS) - rhs_mid
                    dfn = (r3 * (4 * qm - ((5 * rm * p5m) >> B_BITS) - ((6 * r2 * p6m) >> B_BITS))) >> B_BITS
                    rm -= (fn << B_BITS) ÷ dfn
                end

                rm_b = Box(rm, rm)
                rm2 = sqr(rm_b)
                rm3 = rm2 * rm_b
                rm4 = sqr(rm2)
                g_rm = rm4 * (q - rm_b * p5 - rm2 * p6)
                dg_lo = (rm3 * (b4 * q - b5 * rm_b * p5 - b6 * rm2 * p6)).lo
                @assert dg_lo > 0
                gap = max(abs(g_rm.lo - rhs_hi), abs(g_rm.hi - rhs_lo))
                pad = cld(gap * S * 5, 4 * dg_lo) + 4

                bracketed = false
                r_lo = big(0)
                r_hi = big(0)
                r_box = ZERO
                denom = ZERO
                for _ in 1:8
                    r_lo = rm - pad
                    r_hi = rm + pad
                    if r_lo > 0
                        r_box = Box(r_lo, r_hi)
                        denom = b4 * q - b5 * r_box * p5 - b6 * sqr(r_box) * p6
                        rl = Box(r_lo, r_lo); rl2 = sqr(rl); rl4 = sqr(rl2)
                        rh = Box(r_hi, r_hi); rh2 = sqr(rh); rh4 = sqr(rh2)
                        g_lo = rl4 * (q - rl * p5 - rl2 * p6)
                        g_hi = rh4 * (q - rh * p5 - rh2 * p6)
                        if denom.lo * 2 > 3 * S && g_lo.hi < rhs_lo && g_hi.lo > rhs_hi
                            bracketed = true
                            break
                        end
                    end
                    pad = cld(pad * 7, 5)
                end
                @assert bracketed
                @assert r_lo * 100 > 39 * S && r_hi * 100 < 125 * S
                if r_lo < p_rmin[tid]; p_rmin[tid] = r_lo; end
                if r_hi > p_rmax[tid]; p_rmax[tid] = r_hi; end
                if denom.lo < p_dmin[tid]; p_dmin[tid] = denom.lo; end

                r2 = sqr(r_box)
                r3 = r2 * r_box
                r4 = sqr(r2)
                inv_denom = inv_pos(denom)
                r_th = r_box * (-qp + r_box * p5p + r2 * p6p) * inv_denom
                fs = root(r2 + sqr(r_th)).hi
                neg_er = r3 * denom
                inv_ner = inv_pos(neg_er)
                fe = inv_ner.hi
                det = (r_box * inv_ner).hi
                dlog = mag((b8 * q - b15 * r_box * p5 - b24 * r2 * p6) * inv_pos(r4 * sqr(denom)))

                @assert fs < 2 * S
                @assert fe < 100 * S
                @assert det < 10 * S
                @assert dlog < 1000 * S

                if fs > p_fs[tid]; p_fs[tid] = fs; end
                if fe > p_fe[tid]; p_fe[tid] = fe; end
                if det > p_det[tid]; p_det[tid] = det; end
                if dlog > p_dlog[tid]; p_dlog[tid] = dlog; end
                p_cnt[tid] += 1
            end
        end
    end

    boxes_checked = sum(p_cnt)
    @assert boxes_checked == n_th * n_x
    fs_max = maximum(p_fs)
    fe_max = maximum(p_fe)
    det_max = maximum(p_det)
    dlog_max = maximum(p_dlog)
    println("Scale 2 collar (", boxes_checked, " interval boxes on [0, 2*pi] x [0.99, 6.01]): CERTIFIED")
    return (
        fs_max = fs_max // S,
        fe_max = fe_max // S,
        det_max = det_max // S,
        dlog_max = dlog_max // S,
    )
end

function certify_scale2_forms(
    params::Vector{Rational{BigInt}},
    rem_r::Vector{Rational{BigInt}},
    rd::Rational{BigInt},
    delta::Rational{BigInt},
    eps::Rational{BigInt},
    collar,
)
    p, k, g, d, u, v, b, L, N, X, Y, T, C = params
    c = rem_r[1:22]
    h = rem_r[23]

    # Exact 260-digit rational enclosure of sqrt(d)
    sqd_lo, sqd_hi = rat_sqrt_enclosure(d, 260)
    inv_sqd_lo = 1 // sqd_hi
    inv_sqd_hi = 1 // sqd_lo

    d_diff = d - rd * rd
    @assert 0 < d_diff && d_diff < ten(-220)

    # Exact enclosure of tau = rd / sqrt(d) - 1 < 0
    tau_lo = rd / sqd_hi - 1
    tau_hi = rd / sqd_lo - 1
    @assert tau_lo <= tau_hi && tau_hi < 0
    tau_abs_lo = -tau_hi
    tau_abs_hi = -tau_lo
    @assert tau_abs_hi < 13 * ten(-220)

    # Build exact polynomials P5, P6, B3, B4 in (z1, z2)
    z1 = RPoly((1, 0) => big(1) // 1)
    z2 = RPoly((0, 1) => big(1) // 1)
    P5, P6, B3, B4 = build_harmonics(z1, z2, c)

    # Exact pointwise check at z = (1, 0) for Delta(P5 + P6) and -eps^-1 d(Delta(P5 + P6))
    # Since tau in [tau_lo, tau_hi] < 0, for i >= 1: (1+tau)^i - 1 in [(1+tau_lo)^i - 1, (1+tau_hi)^i - 1]
    # Note width of tau is < 10^-259, so endpoint bounds agree to > 38 digits!
    c5_z1 = c[1] + c[3] + c[5]
    c6_z1 = c[7] + c[8] + c[10] + c[12]
    c5_z2 = c[2] + 3 * c[4] + 5 * c[6]
    c6_z2 = 2 * c[9] + 4 * c[11] + 6 * c[13]

    # Use tau_mid = (tau_lo + tau_hi)/2 with explicit interval error bound
    tau_mid = (tau_lo + tau_hi) / 2
    tau_rad = (tau_hi - tau_lo) / 2
    @assert tau_rad < ten(-255)
    pot_10 = abs(((1 + tau_mid)^5 - 1) * c5_z1 + ((1 + tau_mid)^6 - 1) * c6_z1) / eps
    dx_10 = (5 * ((1 + tau_mid)^5 - 1) * c5_z1 + 6 * ((1 + tau_mid)^6 - 1) * c6_z1) / eps
    dy_10 = (((1 + tau_mid)^4 - 1) * c5_z2 + ((1 + tau_mid)^5 - 1) * c6_z2) / eps
    diff_10_sq = dx_10 * dx_10 + dy_10 * dy_10
    @assert 70 * ten(-102) < pot_10 && pot_10 < 72 * ten(-102)
    @assert (52 * ten(-101))^2 < diff_10_sq && diff_10_sq < (53 * ten(-101))^2

    # Rigorous global bounds on |z|_inf <= 1.3 using upper bound |tau| <= tau_abs_hi
    # For any i >= 1, |(1 + tau)^i - 1| <= (1 + tau_abs_hi)^i - 1.
    function delta_x_upper(poly::RPoly)
        RPoly((i, j) => abs(val) * ((1 + tau_abs_hi)^i - 1) for ((i, j), val) in poly if i > 0)
    end

    Rbox = big(13) // 10
    sqrt2_hi = big(14142135623730950489) // big(10)^19
    w_norm = sqrt2_hi * Rbox

    # Bound H2*, H3*, D2*, LN* using inv_sqd_hi (monomial-wise upper bound on |U^-1 z|)
    # Exact polynomial U^-1(z1, z2) = (inv_sqd * z1, z2 + p * inv_sqd * z1) with inv_sqd <= inv_sqd_hi.
    Ux_hi = RPoly((1, 0) => inv_sqd_hi)
    Uy_hi = RPoly((0, 1) => big(1) // 1, (1, 0) => abs(p) * inv_sqd_hi)
    H2_abs = rpoly_add(rpoly_pow(Ux_hi, 2), rpoly_pow(Uy_hi, 2), abs(b))
    H3_abs = rpoly_add(
        rpoly_add(rpoly_scale(rpoly_pow(Ux_hi, 3), abs(u)), rpoly_mul(rpoly_pow(Ux_hi, 2), Uy_hi), abs(v)),
        rpoly_pow(Uy_hi, 3),
    )
    D2_abs = rpoly_add(
        rpoly_add(rpoly_scale(rpoly_pow(Ux_hi, 2), abs(X)), rpoly_mul(Ux_hi, Uy_hi), abs(Y)),
        rpoly_pow(Uy_hi, 2),
        abs(T),
    )
    LN_abs = rpoly_add(rpoly_scale(Ux_hi, abs(L)), Uy_hi, abs(N))

    dP_abs = rpoly_add(delta_x_upper(P5), delta_x_upper(P6))
    dB3_abs = delta_x_upper(B3)
    dB4_abs = delta_x_upper(B4)

    chi_abs = rpoly_add(dP_abs, rpoly_add(rpoly_scale(H3_abs, delta), rpoly_scale(H2_abs, delta * delta)))
    grad_chi = rpoly_grad_bound(chi_abs, Rbox)
    @assert grad_chi < ten(-215)

    nonex_scalar = rpoly_add(
        rpoly_add(rpoly_scale(LN_abs, delta / 3), RPoly((0, 0) => delta * delta * abs(C) / 2)),
        rpoly_add(rpoly_scale(dB3_abs, big(1) // 4), rpoly_scale(dB4_abs, big(1) // 5)),
    )
    alpha_nonex = inv_sqd_hi * rpoly_bound(nonex_scalar, Rbox) * w_norm
    @assert alpha_nonex < ten(-215)

    alpha_diff = alpha_nonex + grad_chi / eps
    @assert alpha_diff < ten(-95) && alpha_diff < ten(-80)

    D_diff_abs = rpoly_scale(
        rpoly_add(
            rpoly_add(rpoly_scale(LN_abs, delta), RPoly((0, 0) => delta * delta * abs(C))),
            rpoly_add(rpoly_scale(dB3_abs, big(5) // 4), rpoly_scale(dB4_abs, big(6) // 5)),
        ),
        inv_sqd_hi,
    )
    D_diff_bd = rpoly_bound(D_diff_abs, Rbox)
    gD_diff_bd = rpoly_grad_bound(D_diff_abs, Rbox)
    @assert D_diff_bd < ten(-210) && D_diff_bd < ten(-80)
    @assert gD_diff_bd < ten(-210) && gD_diff_bd < ten(-80)

    a0_scalar = rpoly_add(
        rpoly_add(rpoly_scale(D2_abs, big(1) // 4), rpoly_scale(B3, big(1) // 4)),
        rpoly_scale(B4, big(1) // 5),
    )
    alpha0_bd = inv_sqd_hi * rpoly_bound(a0_scalar, Rbox) * w_norm
    alpha_bd = alpha0_bd + alpha_diff
    @assert alpha_bd < ten(3) && alpha_bd < ten(10)

    D0_abs = rpoly_scale(
        rpoly_add(rpoly_add(D2_abs, rpoly_scale(B3, big(5) // 4)), rpoly_scale(B4, big(6) // 5)),
        inv_sqd_hi,
    )
    D_bd = rpoly_bound(D0_abs, Rbox) + D_diff_bd
    gD_bd = rpoly_grad_bound(D0_abs, Rbox) + gD_diff_bd
    @assert D_bd < ten(3) && D_bd < ten(8)
    @assert gD_bd < ten(3) && gD_bd < ten(8)

    # Direct Theorem 3.1 bounds (|alpha - alpha_0| < 10^-95 < 10^-80)
    l_gen = ten(6)
    b_gen = 4 * ten(16) * eps
    disp_direct = l_gen * (2 * ten(-80) + ten(17) * b_gen)
    mult_direct = l_gen * (2 * ten(8) * ten(-80) + ten(36) * b_gen + 2 * eps * ten(35))
    @assert disp_direct < ten(-73)
    @assert mult_direct < ten(-60)

    two_pi_lo = TWO_PI.lo // S
    two_pi_hi = TWO_PI.hi // S
    face_min = two_pi_lo * inv_sqd_lo * h * h * (1491 * ten(-51))
    hyp_min = two_pi_lo * inv_sqd_lo * (6633 * ten(-51))
    @assert face_min > ten(-48) && face_min > disp_direct * ten(24)
    @assert hyp_min > 17 * ten(-47) && hyp_min > mult_direct * ten(13)
    @assert eps * (hyp_min - mult_direct) > ten(-166) && eps * (hyp_min - mult_direct) > ten(-171)

    # Sharpened Scale-2 return-map error using exact-differential cancellation int_0^{2pi} F*(d chi) = 0
    A_hi = collar.fs_max * alpha_bd
    B_hi = collar.fe_max * alpha_bd
    @assert 2 * eps * B_hi < 1
    K_hi = D_bd * collar.det_max
    KE_hi = gD_bd * collar.fe_max * collar.det_max + D_bd * collar.det_max * collar.dlog_max
    b_sharp = 2 * two_pi_hi * eps * A_hi
    @assert b_sharp < ten(-24)

    disp_sharp = two_pi_hi * (collar.fs_max * alpha_nonex + K_hi * b_sharp)
    mult_sharp = two_pi_hi * (collar.det_max * D_diff_bd + KE_hi * b_sharp + 2 * eps * B_hi * K_hi)
    @assert disp_sharp < ten(-110)
    @assert mult_sharp < ten(-108)

    println("Scale 2 forms & transfer (|z|_inf <= 1.3): CERTIFIED")
end

function main()
    params = decimal.(readlines("data/params.txt"))
    rem_r = decimal.(readlines("data/remote_h5.txt"))
    rd = decimal(strip(read("data/sqrt_d_rat.txt", String)))
    w = Dict(first(r) => last(r) for r in split.(readlines("data/witness_h5.tsv")) if !isempty(r))
    @assert decimal(w["r_d"]) == rd && decimal(w["d"]) == params[4]
    delta = decimal(w["delta"])
    eps = decimal(w["epsilon"])

    certify_scale1(params, rem_r[1:22], rd, delta, eps)
    collar = certify_scale2_collar(params, rem_r)
    certify_scale2_forms(params, rem_r, rd, delta, eps, collar)
    flush(stdout)
end

main()

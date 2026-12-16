# Independent pure-stdlib zero-float 4,096-tile x 128-arc complex-strip Rouche verifier
# (524,288 complex interval inequalities covering [0, pi] x [-0.05i, +0.05i]).
# Zero external packages, zero floating point, zero transcendental library calls.
include("decimal.jl")

const MPZ = Base.GMP.MPZ
const B_BITS = 128
const S = big(1) << B_BITS
const S2 = S * S

const N_TILES = 1024
const N_VBOX = 4
const TILES = N_TILES * N_VBOX
const N_ARCS = 128
const TOTAL_CHECKS = TILES * N_ARCS
const N_QUAD = 4096
const ORDER = 308
const ETA_NUMS = (28, 36, 43, 50, 57)

const SCALE_12 = big(10)^12
const SCALE_FOURIER = big(10)^99
const SCALE_CAUCHY_VAL = big(10)^73
const SCALE_CAUCHY_DER = big(10)^72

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

function pow_pos(x::Box, e::Int)
    @assert x.lo >= 0 && e >= 0
    res = ONE
    base = x
    k = e
    while k > 0
        if (k & 1) != 0
            res = res * base
        end
        k >>= 1
        if k > 0
            base = sqr(base)
        end
    end
    return res
end

struct CBox
    re::Box
    im::Box
end

Base.:+(a::CBox, b::CBox) = CBox(a.re + b.re, a.im + b.im)
Base.:-(a::CBox, b::CBox) = CBox(a.re - b.re, a.im - b.im)
Base.:*(a::CBox, b::CBox) = CBox(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)
scale(s::Box, a::CBox) = CBox(s * a.re, s * a.im)
cabs(a::CBox) = root(sqr(a.re) + sqr(a.im))

const ZERO = box(0)
const ONE = box(1)
const CONE = CBox(ONE, ZERO)

@inline function cdiv_2exp!(x::BigInt, shift::Int)
    MPZ.neg!(x)
    MPZ.fdiv_q_2exp!(x, shift)
    MPZ.neg!(x)
    return x
end

# Exact alternating-series Machin enclosure of pi (error << 2^-128).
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

# Rigorous point sin/cos via quadrant reduction into [-pi/4, pi/4] + degree-36 Taylor series.
function sin_cos_point(x_int::BigInt)
    hp_mid = (HALF_PI.lo + HALF_PI.hi) >> 1
    q = Int(round(BigInt, x_int // hp_mid))
    t = Box(x_int, x_int) - box(q) * HALF_PI
    @assert abs(t.lo) <= S && abs(t.hi) <= S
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
    # Since |t| <= 1, remainder <= 1/37! < 2^-143 < 1/S.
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

function sinh_cosh_point(x_int::BigInt)
    @assert abs(x_int) * 2 <= S
    t = Box(x_int, x_int)
    t2 = t * t
    ch = ONE
    sh = t
    tc = ONE
    ts = t
    for k in 1:14
        tc = (tc * t2) / ((2 * k - 1) * (2 * k))
        ch = ch + tc
        ts = (ts * t2) / ((2 * k) * (2 * k + 1))
        sh = sh + ts
    end
    # For |t| <= 1/2, tail <= 2 * (1/2)^29 / 29! < 2^-130 < 1/S.
    pad = Box(-big(2), big(2))
    return (sh + pad, ch + pad)
end

function sinh_cosh_box(v::Box)
    sha, cha = sinh_cosh_point(v.lo)
    shb, chb = sinh_cosh_point(v.hi)
    clo = min(cha.lo, chb.lo)
    if v.lo <= 0 && v.hi >= 0
        clo = min(clo, S)
    end
    return (Box(sha.lo, shb.hi), Box(clo, max(cha.hi, chb.hi)))
end

# Exact directed-rounding enclosure of exp(204.8) = (exp(1/5))^1024 via 10 squarings.
function exp_204_8_box()
    x = box(1 // 5)
    acc = ONE
    term = ONE
    for k in 1:30
        term = (term * x) / k
        acc = acc + term
    end
    # Remainder <= 2 * (1/5)^31 / 31! < 2^-180 < 1/S.
    e_fifth = acc + Box(big(0), big(2))
    return pow_pos(e_fifth, 1024)
end

# Verify algebraic identity between Cartesian Q4*, D2* and harmonic forms over complex boxes.
function verify_harmonic_identities(p, k, g, d, X, Y, T, inv_ds, a_q, b0_q, D0_q, D1_q, D2_q)
    p_b, k_b, g_b, d_b = box(p), box(k), box(g), box(d)
    X_b, Y_b, T_b = box(X), box(Y), box(T)
    for j in 1:10
        u_int = fld(S * j, 3)
        v_int = fld(S * (j - 5), 100)
        su, cu = sin_cos_point(u_int)
        shv, chv = sinh_cosh_point(v_int)
        s1 = CBox(su * chv, cu * shv)
        c1 = CBox(cu * chv, -(su * shv))
        su2, cu2 = sin_cos_point(2 * u_int)
        shv2, chv2 = sinh_cosh_point(2 * v_int)
        s2 = CBox(su2 * chv2, cu2 * shv2)
        c2 = CBox(cu2 * chv2, -(su2 * shv2))
        su4, cu4 = sin_cos_point(4 * u_int)
        shv4, chv4 = sinh_cosh_point(4 * v_int)
        s4 = CBox(su4 * chv4, cu4 * shv4)
        c4 = CBox(cu4 * chv4, -(su4 * shv4))
        x = scale(inv_ds, c1)
        y = s1 + scale(p_b, x)
        t1 = s1 * (y - scale(k_b, x)) - scale(d_b, x * x)
        t2 = scale(g_b, x * s1)
        q_cart = t1 * t1 + t2 * t2
        q_harm = CONE + scale(b0_q, CONE - c4) - scale(a_q / 2, s4)
        d_cart = scale(X_b, x * x) + scale(Y_b, x * y) + scale(T_b, y * y)
        d_harm = CBox(D0_q, ZERO) + scale(D1_q, c2) + scale(D2_q, s2)
        dq = q_cart - q_harm
        dd = d_cart - d_harm
        @assert max(abs(dq.re.lo), abs(dq.re.hi), abs(dq.im.lo), abs(dq.im.hi)) * big(10)^30 < S
        @assert max(abs(dd.re.lo), abs(dd.re.hi), abs(dd.im.lo), abs(dd.im.hi)) * big(10)^30 < S
    end
end

function main()
    vals = decimal.(readlines("data/params.txt"))
    rem = box.(decimal.(readlines("data/remote_h5.txt")))
    roots = parse.(Int, readlines("data/roots_h5.txt"))
    @assert length(vals) == 13 && length(rem) == 23 && length(roots) == 22

    p, k, g, d = vals[1:4]
    X, Y, T = vals[10:12]
    ds = root(box(d))
    inv_ds = inv_pos(ds)
    a_q = box(p - k) * inv_ds
    b0_q = box(((p - k)^2 / d + g^2 / d - 4) / 8)
    XX = (X + Y * p + T * p^2) / d
    D0_q = box((XX + T) / 2)
    D1_q = box((XX - T) / 2)
    D2_q = box((Y + 2 * T * p) / 2) * inv_ds
    p5c, p6c, b3c, b4c, h = rem[1:6], rem[7:13], rem[14:17], rem[18:22], rem[23]

    verify_harmonic_identities(p, k, g, d, X, Y, T, inv_ds, a_q, b0_q, D0_q, D1_q, D2_q)

    for en in ETA_NUMS
        @assert en * en < 2 * 100 * 100
    end

    rho = box(1 // 20)
    half_rho = rho / 2
    t_disk = box(127 // 100)
    t2_disk = t_disk * t_disk

    arc_tables = Vector{Vector{NTuple{3, BigInt}}}(undef, length(ETA_NUMS))
    for (ei, en) in enumerate(ETA_NUMS)
        eta = box(en // 100)
        tab = Vector{NTuple{3, BigInt}}(undef, N_ARCS)
        for j in 0:(N_ARCS - 1)
            ph0 = (TWO_PI * box(j)) / N_ARCS
            ph1 = (TWO_PI * box(j + 1)) / N_ARCS
            sp, cp = sin_cos_box(Box(ph0.lo, ph1.hi))
            w = CBox(ONE + eta * cp, eta * sp)
            w2 = w * w
            lhs_lo = cabs(w2 * w2 - CONE).lo
            @assert lhs_lo > 0
            wa = cabs(w)
            wa2 = sqr(wa)
            wa4 = sqr(wa2)
            tab[j + 1] = (lhs_lo, (wa4 * wa).hi, (wa4 * wa2).hi)
        end
        arc_tables[ei] = tab
    end

    v_boxes = (
        Box(-rho.hi, -half_rho.lo),
        Box(-half_rho.hi, big(0)),
        Box(big(0), half_rho.hi),
        Box(half_rho.lo, rho.hi),
    )
    v_sc = [[sinh_cosh_box(box(m) * vb) for m in 1:6] for vb in v_boxes]

    nt = max(1, Threads.nthreads())
    p_qre = [big(10) * S for _ in 1:nt]
    p_qabs = [big(10) * S for _ in 1:nt]
    p_marg = [big(10) * S for _ in 1:nt]
    p_mint = [big(0) for _ in 1:nt]
    p_hist = [zeros(Int, length(ETA_NUMS)) for _ in 1:nt]
    p_tiles = zeros(Int, nt)
    p_checks = zeros(Int, nt)

    Threads.@threads for tid in 1:nt
        i0 = div((tid - 1) * N_TILES, nt)
        i1 = div(tid * N_TILES, nt) - 1
        tmp1, tmp2, tmp3 = big(0), big(0), big(0)
        m_eta, best_m = big(0), big(0)
        for kt in i0:i1
            u0 = (PI_BOX * box(kt)) / N_TILES
            u1 = (PI_BOX * box(kt + 1)) / N_TILES
            ub = Box(u0.lo, u1.hi)
            u_sc = [sin_cos_box(box(m) * ub) for m in 1:6]
            for vi in 1:N_VBOX
                sc = Vector{Tuple{CBox, CBox}}(undef, 6)
                for m in 1:6
                    su, cu = u_sc[m]
                    shv, chv = v_sc[vi][m]
                    sc[m] = (CBox(su * chv, cu * shv), CBox(cu * chv, -(su * shv)))
                end
                (s1, c1), (s2, c2), (s3, c3), (s4, c4), (s5, c5), (s6, c6) = sc
                qv = CONE + scale(b0_q, CONE - c4) - scale(a_q / 2, s4)
                d2v = CBox(D0_q, ZERO) + scale(D1_q, c2) + scale(D2_q, s2)
                pv5 = scale(p5c[1], c1) + scale(p5c[2], s1) + scale(p5c[3], c3) + scale(p5c[4], s3) + scale(p5c[5], c5) + scale(p5c[6], s5)
                pv6 = CBox(p6c[1], ZERO) + scale(p6c[2], c2) + scale(p6c[3], s2) + scale(p6c[4], c4) + scale(p6c[5], s4) + scale(p6c[6], c6) + scale(p6c[7], s6)
                bv3 = scale(b3c[1], c1) + scale(b3c[2], s1) + scale(b3c[3], c3) + scale(b3c[4], s3)
                bv4 = CBox(b4c[1], ZERO) + scale(b4c[2], c2) + scale(b4c[3], s2) + scale(b4c[4], c4) + scale(b4c[5], s4)

                q_re_lo = qv.re.lo
                q_abs_lo = cabs(qv).lo
                @assert q_re_lo > 0 && q_abs_lo > 0
                if q_re_lo < p_qre[tid]
                    p_qre[tid] = q_re_lo
                end
                if q_abs_lo < p_qabs[tid]
                    p_qabs[tid] = q_abs_lo
                end

                q_lo_box = Box(q_abs_lo, q_abs_lo)
                r0_hi = inv_pos(root(root(q_lo_box))).hi
                r0_box = Box(r0_hi, r0_hi)
                iq_lo = inv_pos(q_lo_box)
                at_hi = (cabs(pv5) * r0_box * iq_lo * t_disk).hi
                bt2_hi = (cabs(pv6) * sqr(r0_box) * iq_lo * t2_disk).hi

                MPZ.set!(best_m, -S)
                best_ei = 0
                for ei in 1:length(ETA_NUMS)
                    MPZ.set!(m_eta, big(10) * S)
                    tab = arc_tables[ei]
                    @inbounds for j in 1:N_ARCS
                        lhs_lo, w5_hi, w6_hi = tab[j]
                        MPZ.mul!(tmp1, at_hi, w5_hi)
                        cdiv_2exp!(tmp1, B_BITS)
                        MPZ.mul!(tmp2, bt2_hi, w6_hi)
                        cdiv_2exp!(tmp2, B_BITS)
                        MPZ.add!(tmp1, tmp1, tmp2)
                        MPZ.sub!(tmp3, lhs_lo, tmp1)
                        if tmp3 < m_eta
                            MPZ.set!(m_eta, tmp3)
                        end
                    end
                    if m_eta > best_m
                        MPZ.set!(best_m, m_eta)
                        best_ei = ei
                    end
                end
                @assert best_m > 0 && best_ei > 0
                if best_m < p_marg[tid]
                    p_marg[tid] = BigInt(0)
                    MPZ.set!(p_marg[tid], best_m)
                end
                p_hist[tid][best_ei] += 1
                p_tiles[tid] += 1
                p_checks[tid] += N_ARCS

                r_tile = r0_box * box((100 + ETA_NUMS[best_ei]) // 100)
                r2 = sqr(r_tile)
                r4 = sqr(r2)
                m_tile = (r4 * (cabs(d2v) / 4 + t_disk * r_tile * cabs(bv3) / 4 + t2_disk * r2 * cabs(bv4) / 5)).hi
                if m_tile > p_mint[tid]
                    p_mint[tid] = m_tile
                end
            end
        end
    end

    @assert sum(p_tiles) == TILES
    @assert sum(p_checks) == TOTAL_CHECKS
    hist = sum(p_hist)
    @assert sum(hist) == TILES

    qre = minimum(p_qre)
    qabs = minimum(p_qabs)
    marg = minimum(p_marg)
    mint = maximum(p_mint)

    # Derived disk radius, Fourier tail, and Cauchy Taylor tails.
    x_disk_lo = (t2_disk * inv_pos(h)).lo
    x_disk_box = Box(x_disk_lo, x_disk_lo)
    @assert roots[end] + 1 + 5 == 605
    r_cauchy = box(1 // 20)
    x_eval = box(605 // 100)

    # Exact rational Fourier and Cauchy Taylor tails (zero fixed-point underflow).
    exp2048 = exp_204_8_box()
    fourier_rat = (2 * mint // S) // ((exp2048.lo - S) // S)
    fourier_num = ceil(BigInt, fourier_rat * SCALE_FOURIER)

    ratio_rat = (605 // 100) // (x_disk_lo // S)
    @assert ratio_rat < 63 // 100
    cauchy_val_rat = (mint // S) * (ratio_rat^(ORDER + 1)) // (1 - ratio_rat)
    cauchy_val_num = ceil(BigInt, cauchy_val_rat * SCALE_CAUCHY_VAL)
    cauchy_der_num = ceil(BigInt, cauchy_val_rat * 20 * SCALE_CAUCHY_DER)

    q_re_num = fld(qre * SCALE_12, S)
    q_abs_num = fld(qabs * SCALE_12, S)
    marg_num = fld(marg * SCALE_12, S)
    mint_num = cld(mint * SCALE_12, S)
    xdisk_num = fld(x_disk_lo * SCALE_12, S)

    # Strict sanity checks matching manuscript thresholds.
    @assert q_re_num * 1000 > 565 * SCALE_12
    @assert q_abs_num * 100000 > 53998 * SCALE_12
    @assert marg_num * 100 > 20 * SCALE_12
    @assert mint_num < 21 * SCALE_12
    @assert xdisk_num * 1000000 > 9721588 * SCALE_12
    @assert fourier_num < 50714 * big(10)^7
    @assert cauchy_val_num < 13246 * big(10)^7
    @assert cauchy_der_num < 26492 * big(10)^7

    println("tiles\t", TILES, "\t1")
    println("arcs_per_tile\t", N_ARCS, "\t1")
    println("total_checks\t", TOTAL_CHECKS, "\t1")
    println("rho\t1\t20")
    println("t_disk\t127\t100")
    println("x_eval\t605\t100")
    println("r_cauchy\t1\t20")
    println("taylor_order\t", ORDER, "\t1")
    println("n_quad\t", N_QUAD, "\t1")
    for (en, cnt) in zip(ETA_NUMS, hist)
        println("eta_", en, "_count\t", cnt, "\t1")
    end
    println("q_re_min\t", q_re_num, "\t", SCALE_12)
    println("q_abs_min\t", q_abs_num, "\t", SCALE_12)
    println("rouche_margin_min\t", marg_num, "\t", SCALE_12)
    println("m_int_max\t", mint_num, "\t", SCALE_12)
    println("x_disk_min\t", xdisk_num, "\t", SCALE_12)
    println("fourier_tail_max\t", fourier_num, "\t", SCALE_FOURIER)
    println("cauchy_val_max\t", cauchy_val_num, "\t", SCALE_CAUCHY_VAL)
    println("cauchy_der_max\t", cauchy_der_num, "\t", SCALE_CAUCHY_DER)
    flush(stdout)
end

main()

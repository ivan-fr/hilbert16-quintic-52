# Directed dyadic arithmetic for all 44 remote quintic strip faces.
# Zero external packages, zero floating point, zero transcendental functions.
include("decimal.jl")

const B_BITS = isdefined(@__MODULE__, :SERIES_BITS) ? SERIES_BITS : 448
const S = big(1) << B_BITS
const N = 4096
const N_HALF = N ÷ 2
const SCALE64 = big(10)^64

struct Box
    lo::BigInt
    hi::BigInt
    function Box(a, b)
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

function root(x::Box)
    @assert x.lo >= 0
    Box(isqrt(x.lo << B_BITS), isqrt(x.hi << B_BITS) + 1)
end

mag(x::Box) = max(abs(x.lo), abs(x.hi))

const UNIT = box(1)
const ZERO = box(0)
const B4 = box(4)
const B5 = box(5)
const B6 = box(6)

function sample(coeff)
    vals = decimal.(readlines("data/params.txt"))
    @assert length(vals) == 13
    p, k, g, d = vals[1:4]
    X, Y, T = vals[10:12]
    ds = root(box(d))
    invroot = Box(fld(S^2, ds.hi), cld(S^2, ds.lo))
    a = box(p - k) * invroot
    q0 = box(((p - k)^2 / d + g^2 / d - 4) / 8)
    q1 = -a / 2
    XX = (X + Y * p + T * p^2) / d
    D0, D1, D2 = box((XX + T) / 2), box((XX - T) / 2), box((Y + 2 * T * p) / 2) * invroot
    @assert 1000 * mag(q0) < 216 * S && 1000 * mag(q1) < 43 * S
    @assert 102 * sum(mag, (D0, D1, D2)) < 300 * S
    @assert 2 * sum(mag, coeff[1:6]) < S
    @assert 10 * sum(mag, coeff[7:13]) < S
    @assert sum(mag, coeff[14:17]) < 4 * S
    @assert sum(mag, coeff[18:22]) < 2 * S

    # Ten halvings from pi/2 give cos(pi/2048), sin(pi/2048) via exact integer isqrt.
    u0 = ZERO
    for _ in 1:10
        u0 = root((UNIT + u0) / 2)
    end
    v0 = root(UNIT - u0 * u0)

    # Binary-tree angle doubling table for 2^b * (pi/2048), b = 0..10.
    tab = Vector{Tuple{Box, Box}}(undef, 11)
    uc, vs = u0, v0
    for b in 1:11
        tab[b] = (uc, vs)
        uc, vs = uc * uc - vs * vs, uc * vs + vs * uc
    end
    # Verify 2^11 * (pi/2048) = pi => cos(pi) = -1, sin(pi) = 0.
    @assert uc.lo <= -S <= uc.hi && vs.lo <= 0 <= vs.hi

    out = Vector{NTuple{6, Box}}(undef, N_HALF)
    for idx in 0:(N_HALF - 1)
        c1, s1 = UNIT, ZERO
        for bit in 0:10
            if (idx & (1 << bit)) != 0
                cb, sb = tab[bit + 1]
                c1, s1 = c1 * cb - s1 * sb, s1 * cb + c1 * sb
            end
        end
        c2, s2 = c1 * c1 - s1 * s1, c1 * s1 + s1 * c1
        c3, s3 = c1 * c2 - s1 * s2, c1 * s2 + s1 * c2
        c4, s4 = c2 * c2 - s2 * s2, c2 * s2 + s2 * c2
        c5, s5 = c1 * c4 - s1 * s4, c1 * s4 + s1 * c4
        c6, s6 = c3 * c3 - s3 * s3, c3 * s3 + s3 * c3
        q = UNIT + q0 * (UNIT - c4) + q1 * s4
        D = D0 + D1 * c2 + D2 * s2
        P5 = coeff[1] * c1 + coeff[2] * s1 + coeff[3] * c3 + coeff[4] * s3 + coeff[5] * c5 + coeff[6] * s5
        P6 = coeff[7] + coeff[8] * c2 + coeff[9] * s2 + coeff[10] * c4 + coeff[11] * s4 + coeff[12] * c6 + coeff[13] * s6
        B3 = coeff[14] * c1 + coeff[15] * s1 + coeff[16] * c3 + coeff[17] * s3
        B4 = coeff[18] + coeff[19] * c2 + coeff[20] * s2 + coeff[21] * c4 + coeff[22] * s4
        out[idx + 1] = (q, D, P5, P6, B3, B4)
    end
    return out
end

const S2 = S * S
const RIGHT = S^7
const RAD_PAD = S >> 300

function radius(q::Box, a::Box, b::Box)
    # Locate a candidate root by pure-integer Newton on midpoints.
    qm = (q.lo + q.hi) >> 1
    am = (a.lo + a.hi) >> 1
    bm = (b.lo + b.hi) >> 1
    m = isqrt(isqrt((S^5) ÷ qm))
    for _ in 1:8
        m2 = (m * m) >> B_BITS
        m3 = (m2 * m) >> B_BITS
        m4 = (m2 * m2) >> B_BITS
        f = ((m4 * (qm - ((am * m) >> B_BITS) - ((bm * m2) >> B_BITS))) >> B_BITS) - S
        df = (m3 * (4 * qm - ((5 * am * m) >> B_BITS) - ((6 * bm * m2) >> B_BITS))) >> B_BITS
        m -= (f << B_BITS) ÷ df
    end
    l = m - RAD_PAD
    u = m + RAD_PAD
    # Certify both residual signs and radial monotonicity against the full box.
    @assert 0 < l < u && 5 * u < 9 * S
    r = Box(l, u)
    @assert (B4 * q - B5 * a * r - B6 * b * (r * r)).lo > 0
    l2 = l * l
    u2 = u * u
    @assert (l2 * l2) * (q.hi * S2 - l * a.lo * S - l2 * b.lo) < RIGHT
    @assert (u2 * u2) * (q.lo * S2 - u * a.hi * S - u2 * b.hi) > RIGHT
    return r
end

function main()
    v = box.(decimal.(readlines("data/remote_h5.txt")))
    @assert length(v) == 23 && 16 * S < 100 * v[23].lo && 100 * v[23].hi < 17 * S
    h = v[23]
    roots = parse.(Int, readlines("data/roots_h5.txt"))
    @assert length(roots) == 22
    grid = sample(v)
    table = readlines("data/bounds_h5.tsv")
    @assert length(table) == 44 && N > 204 * 20 && big(7)^102 - 1 > 46 * big(10)^82

    results = Vector{Tuple{Int, BigInt, BigInt}}(undef, 44)
    err = cld(S, big(10)^85)
    jobs = [(2 * (s - 1) + (side == -1 ? 0 : 1), roots[s], side, s) for s in 1:22 for side in (-1, 1)]

    Threads.@threads for job_idx in 1:44
        face_idx, rn, side, strip_id = jobs[job_idx]
        t = root((h * box(rn + side)) / 100)
        t2 = t * t
        total = ZERO
        for (q, D, P5, P6, B3, B4) in grid
            tP5 = t * P5
            t2P6 = t2 * P6
            for sgn in (1, -1)
                a = sgn == 1 ? tP5 : -tP5
                b3s = sgn == 1 ? B3 : -B3
                r = radius(q, a, t2P6)
                r2 = r * r
                r4 = r2 * r2
                tr = t * r
                t2r2 = tr * tr
                total = total + r4 * (D / 4 + (tr * b3s) / 4 + (t2r2 * B4) / 5)
            end
        end
        integral = total / N
        lo = fld((integral.lo - err) * SCALE64, S)
        hi = cld((integral.hi + err) * SCALE64, S)
        @assert hi == lo + 1
        sigma = isodd(strip_id) ? -1 : 1
        @assert (side * sigma > 0 ? lo > 10^15 : hi < -(10^15))
        results[job_idx] = (face_idx, lo, hi)
    end

    for (k, (face_idx, lo, hi)) in enumerate(results)
        @assert [face_idx, lo, hi] == parse.(BigInt, split(table[k]))
        println(face_idx, "\t", lo, "\t", hi)
    end
    flush(stdout)
end

if abspath(PROGRAM_FILE) == (@__FILE__)
    main()
end

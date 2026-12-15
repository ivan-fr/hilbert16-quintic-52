# Independent pure-stdlib directed-rounding integer verification of all 309
# Lagrange-Burmann Taylor coefficients in y = X_*/16 and all 22 remote strips.
# Zero external packages, zero floating point, zero transcendental functions.
const SERIES_BITS = 832
include("remote.jl")

const MPZ = Base.GMP.MPZ
const ORDER = 308
const SCALE80 = big(10)^80

@inline function cdiv_2exp!(out::BigInt, x::BigInt, shift::Int)
    MPZ.neg!(out, x)
    MPZ.fdiv_q_2exp!(out, shift)
    MPZ.neg!(out)
    return out
end

# Exact directed-rounding interval product: [rlo, rhi] encloses [alo, ahi] * [xlo, xhi] * mult / 2^shift
# for positive integer mult > 0 and shift >= 0, with zero heap allocations.
function mul_iv_scale!(
    rlo::BigInt, rhi::BigInt,
    alo::BigInt, ahi::BigInt,
    xlo::BigInt, xhi::BigInt,
    mult::Int, shift::Int,
    t1::BigInt, t2::BigInt, t3::BigInt, t4::BigInt
)
    if alo >= 0
        if xlo >= 0
            MPZ.mul!(t1, alo, xlo); MPZ.mul!(t2, ahi, xhi)
        elseif xhi <= 0
            MPZ.mul!(t1, ahi, xlo); MPZ.mul!(t2, alo, xhi)
        else
            MPZ.mul!(t1, ahi, xlo); MPZ.mul!(t2, ahi, xhi)
        end
    elseif ahi <= 0
        if xlo >= 0
            MPZ.mul!(t1, alo, xhi); MPZ.mul!(t2, ahi, xlo)
        elseif xhi <= 0
            MPZ.mul!(t1, ahi, xhi); MPZ.mul!(t2, alo, xlo)
        else
            MPZ.mul!(t1, alo, xhi); MPZ.mul!(t2, alo, xlo)
        end
    else
        MPZ.mul!(t1, alo, xlo)
        MPZ.mul!(t2, alo, xhi)
        MPZ.mul!(t3, ahi, xlo)
        MPZ.mul!(t4, ahi, xhi)
        if t2 < t1; MPZ.set!(t1, t2); end
        if t3 < t1; MPZ.set!(t1, t3); end
        if t4 < t1; MPZ.set!(t1, t4); end
        MPZ.mul!(t2, alo, xlo)
        MPZ.mul!(t3, alo, xhi)
        if t3 > t2; MPZ.set!(t2, t3); end
        MPZ.mul!(t3, ahi, xlo)
        if t3 > t2; MPZ.set!(t2, t3); end
        if t4 > t2; MPZ.set!(t2, t4); end
    end
    if mult != 1
        MPZ.mul_si!(t1, mult)
        MPZ.mul_si!(t2, mult)
    end
    MPZ.fdiv_q_2exp!(rlo, t1, shift)
    cdiv_2exp!(rhi, t2, shift)
    return nothing
end

function series()
    v = box.(decimal.(readlines("data/remote_h5.txt")))
    @assert length(v) == 23
    h = v[23]
    @assert 16 * S < 100 * h.lo && 100 * h.hi < 17 * S
    grid = sample(v)
    @assert length(grid) == N_HALF

    c54 = box(5 // 4)
    c65 = box(6 // 5)
    k_big = [big(k) for k in 1:(2 * ORDER + 2)]

    nchunks = max(1, Threads.nthreads())
    chunk_size = cld(N_HALF, nchunks)
    partials = [Vector{Box}(undef, ORDER + 1) for _ in 1:nchunks]

    Threads.@threads for cid in 1:nchunks
        i0 = (cid - 1) * chunk_size + 1
        i1 = min(cid * chunk_size, N_HALF)
        local_sum = fill(ZERO, ORDER + 1)
        if i0 <= i1
            slo = [big(0) for _ in 1:(2 * ORDER + 1)]
            shi = [big(0) for _ in 1:(2 * ORDER + 1)]
            t1, t2, t3, t4 = big(0), big(0), big(0), big(0)
            p1lo, p1hi, p2lo, p2hi = big(0), big(0), big(0), big(0)
            sumlo, sumhi = big(0), big(0)

            for idx in i0:i1
                q, D2, P5, P6, B3, B4 = grid[idx]
                @assert q.lo > 0
                iq = Box(fld(S^2, q.hi), cld(S^2, q.lo))
                r0_2 = root(iq)           # q^(-1/2)
                a = P5 * iq
                b = P6 * iq
                c_b3 = c54 * B3
                c_b4 = c65 * B4
                r0_pow = iq               # q^(-1) = r0^4

                for m in 0:ORDER
                    km = 2 * m
                    MPZ.set!(slo[1], S)
                    MPZ.set!(shi[1], S)
                    if km >= 1
                        # s[1] = ((m + 2) / 2) * a
                        MPZ.mul_si!(t1, a.lo, m + 2)
                        MPZ.fdiv_q_2exp!(slo[2], t1, 1)
                        MPZ.mul_si!(t2, a.hi, m + 2)
                        cdiv_2exp!(shi[2], t2, 1)
                    end
                    @inbounds for k in 2:km
                        # s[k] = (((2k + m)/2) * a * s[k-1] + (k + m) * b * s[k-2]) / k
                        mul_iv_scale!(p1lo, p1hi, a.lo, a.hi, slo[k], shi[k], 2 * k + m, B_BITS + 1, t1, t2, t3, t4)
                        mul_iv_scale!(p2lo, p2hi, b.lo, b.hi, slo[k - 1], shi[k - 1], k + m, B_BITS, t1, t2, t3, t4)
                        MPZ.add!(sumlo, p1lo, p2lo)
                        MPZ.add!(sumhi, p1hi, p2hi)
                        MPZ.fdiv_q!(slo[k + 1], sumlo, k_big[k])
                        MPZ.cdiv_q!(shi[k + 1], sumhi, k_big[k])
                    end

                    s_km = Box(copy(slo[km + 1]), copy(shi[km + 1]))
                    val = D2 * s_km
                    if m >= 1
                        s_km1 = Box(copy(slo[km]), copy(shi[km]))
                        s_km2 = Box(copy(slo[km - 1]), copy(shi[km - 1]))
                        val = val + c_b3 * s_km1 + c_b4 * s_km2
                    end
                    pref = r0_pow / (2 * m + 4)
                    local_sum[m + 1] = local_sum[m + 1] + pref * val
                    if m < ORDER
                        r0_pow = r0_pow * r0_2
                    end
                end
            end
        end
        partials[cid] = local_sum
    end

    # Deterministic merge in chunk order and scaling to y = X_*/16.
    out = fill(ZERO, ORDER + 1)
    for cid in 1:nchunks
        for m in 1:(ORDER + 1)
            out[m] = out[m] + partials[cid][m]
        end
    end

    hs = box(16) * h
    hs_pow = UNIT
    scaled_coeffs = Vector{Box}(undef, ORDER + 1)
    for m in 1:(ORDER + 1)
        scaled_coeffs[m] = (out[m] / N_HALF) * hs_pow
        hs_pow = hs_pow * hs
    end
    return scaled_coeffs, h
end

function certify(table::Vector{BigInt}, h::Box)
    @assert length(table) == ORDER + 1
    roots = parse.(Int, readlines("data/roots_h5.txt"))
    @assert length(roots) == 22

    # Exact analytic disk, Fourier, and Cauchy tail inequalities (X_disk > 9.72, X_eval = 6.05, M_int <= 23).
    @assert box(127 // 100).lo^2 * 100 > 972 * h.hi * S
    @assert big(7)^102 - 1 > 46 * big(10)^82
    @assert 23 * big(605)^309 * 972 * big(10)^61 < big(972)^309 * (972 - 605)
    @assert 20 * 23 * big(605)^309 * 972 * big(10)^59 < big(972)^309 * (972 - 605)

    # Exact integer finite remainder bounds for m = 85..308 on y = X_*/16 <= 3/8.
    rem_val = big(0)
    rem_der = big(0)
    for m in 85:ORDER
        a = table[m + 1]
        mg = max(abs(a), abs(a + 1))
        rem_val += mg * big(3)^m * big(8)^(ORDER - m)
        rem_der += m * mg * big(3)^(m - 1) * big(8)^(ORDER + 1 - m)
    end
    @assert rem_val * big(10)^64 < SCALE80 * big(8)^ORDER
    @assert rem_der * big(10)^63 < 16 * SCALE80 * big(8)^ORDER

    # Exact integer Horner translation of T_84 to X_* = r_num/100 + z/100, z in [-1, 1].
    head = table[1:85]
    unit = SCALE80 * big(1600)^84
    err_val = unit ÷ big(10)^58
    err_der = unit ÷ big(10)^57
    for (idx, rn) in enumerate(roots)
        scale = big(1)
        coeff = BigInt[]
        for a in reverse(head)
            u = a * scale
            nxt = BigInt[]
            prev = u
            for c in coeff
                push!(nxt, prev + rn * c)
                prev = c
            end
            push!(nxt, prev)
            coeff = nxt
            scale *= 1600
        end
        @assert length(coeff) == 85
        s = isodd(idx) ? -1 : 1
        mg = sum(abs, coeff)
        rest = sum(abs(coeff[i + 1]) * i for i in 2:84)
        slope = 100 * (s * coeff[2] - rest) - err_der
        val_bd = mg + err_val
        plus = sum(coeff)
        minus = sum(iseven(i) ? coeff[i + 1] : -coeff[i + 1] for i in 0:84)
        @assert slope * big(10)^48 > unit
        @assert ((rn - 1) * slope - 200 * val_bd) * big(10)^48 > 200 * unit
        @assert (s * plus - err_val) * big(10)^49 > unit
        @assert (-s * minus - err_val) * big(10)^49 > unit
    end
end

function verify_series()
    coeff, h = series()
    table = BigInt[]
    for (m, t) in enumerate(coeff)
        lo = fld(t.lo * SCALE80, S)
        hi = cld(t.hi * SCALE80, S)
        @assert hi == lo + 1 && lo * S < t.lo * SCALE80 && t.hi * SCALE80 < hi * S
        push!(table, lo)
    end
    certify(table, h)
    for (m, lo) in enumerate(table)
        println(m - 1, "\t", lo, "\t", lo + 1)
    end
    flush(stdout)
end

verify_series()

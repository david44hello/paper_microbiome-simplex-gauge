# Cryptographic Timestamp Proof — paper_microbiome-simplex-gauge (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_microbiome-simplex-gauge (v4)`
- **Proof Package Generated:** `2026-12-25 13:10:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1adb16569692a91862ede907814c6bcc18e0c201b5d50d155af0f2a548539d48`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 13:10:22 UTC** (signed by DigiCert, serial `0x81528FEB090EDD0899A9B6F4AC842928`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 13:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `microbiome_simplex_gauge_v4.pdf` | 835,358 | `49204b79b5659207f6460c6e658d103491c4c29b771526af1892a3c3e3a8f2fa` |
| `microbiome_simplex_gauge_v4.tex` | 94,985 | `9414778915bb2592d9ffd4cf14e74faa86eda75ec093c4e94567b51129e5335c` |
| `microbiome_simplex_gauge_v4_source.zip` | 188,608 | `b3c72c979a5e5f7b524bdc0e0da94d74f7c626c79ed878f793f820fc394822d5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1adb16569692a91862ede907814c6bcc18e0c201b5d50d155af0f2a548539d48`) at **`2026-12-25 13:10:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `microbiome_simplex_gauge_v4.pdf.tsr` certifies `microbiome_simplex_gauge_v4.pdf` (SHA-256 `49204b79b5659207f6460c6e658d103491c4c29b771526af1892a3c3e3a8f2fa`) at **`2026-12-25 13:10:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1adb16569692a91862ede907814c6bcc18e0c201b5d50d155af0f2a548539d48`) — **Pending Bitcoin confirmation — submitted 2026-12-25 13:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `microbiome_simplex_gauge_v4.pdf.ots` certifies `microbiome_simplex_gauge_v4.pdf` (SHA-256 `49204b79b5659207f6460c6e658d103491c4c29b771526af1892a3c3e3a8f2fa`) — **Pending Bitcoin confirmation — submitted 2026-12-25 13:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25629630
- **GitHub:** https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25629630`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_microbiome-simplex-gauge/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_microbiome-simplex-gauge`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_microbiome-simplex-gauge (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `microbiome_simplex_gauge_v4.pdf` and `microbiome_simplex_gauge_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

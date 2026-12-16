// SPDX-License-Identifier: Apache-2.0 OR MIT
#pragma once

#include <array>
#include <cerrno>
#include <cstdint>
#include <fcntl.h>
#include <string>
#include <sys/stat.h>
#include <unistd.h>

// A trusted supervisor supplies one private local directory across starts.
// Each empty subdirectory burns one public funding leaf. No expiry or GC
// here: only the ordering authority knows when a leaf can never recur.
class dpw_resident_journal {
    int fd = -1;

    static std::string name(const std::array<uint8_t, 32> & leaf) {
        static constexpr char hex[] = "0123456789abcdef";
        std::string key = "dpw1-";
        for (auto b : leaf) {
            key += hex[b >> 4];
            key += hex[b & 15];
        }
        return key;
    }

public:
    dpw_resident_journal() = default;
    dpw_resident_journal(const dpw_resident_journal &) = delete;
    dpw_resident_journal & operator=(const dpw_resident_journal &) = delete;
    ~dpw_resident_journal() { if (fd >= 0) ::close(fd); }

    bool attach(const std::string & path) {
        if (fd >= 0) return false;
        fd = ::open(path.c_str(), O_DIRECTORY | O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
        struct stat st{};
        return fd >= 0 && ::fstat(fd, &st) == 0 && st.st_uid == ::geteuid()
            && (st.st_mode & 0777) == 0700 && ::fsync(fd) == 0;
    }

    bool active() const { return fd >= 0; }

    bool available(const std::array<uint8_t, 32> & leaf) const {
        if (!active()) return true;
        struct stat st{};
        return ::fstatat(fd, name(leaf).c_str(), &st, AT_SYMLINK_NOFOLLOW) < 0 && errno == ENOENT;
    }

    // mkdirat is the single-winner point across processes. Never acknowledge
    // before the directory entry is durable. An uncertain sync burns the leaf.
    bool consume(const std::array<uint8_t, 32> & leaf) const {
        return !active() || (::mkdirat(fd, name(leaf).c_str(), 0700) == 0 && ::fsync(fd) == 0);
    }
};

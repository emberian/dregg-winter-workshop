// The test validator normally binds the faucet to INADDR_ANY even with
// --bind-address. Keep all IP listeners of this process on loopback.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <netinet/in.h>
#include <sys/socket.h>
int bind(int fd, const struct sockaddr *addr, socklen_t len) {
    int (*real_bind)(int, const struct sockaddr *, socklen_t) = dlsym(RTLD_NEXT,"bind");
    if (addr->sa_family == AF_INET && len == sizeof(struct sockaddr_in)) {
        struct sockaddr_in local = *(const struct sockaddr_in *)addr;
        local.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        return real_bind(fd,(struct sockaddr *)&local,len);
    }
    if (addr->sa_family == AF_INET6 && len == sizeof(struct sockaddr_in6)) {
        struct sockaddr_in6 local = *(const struct sockaddr_in6 *)addr;
        local.sin6_addr = in6addr_loopback;
        return real_bind(fd,(struct sockaddr *)&local,len);
    }
    return real_bind(fd,addr,len);
}
